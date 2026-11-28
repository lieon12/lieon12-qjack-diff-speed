// Fast drop-in for makefun-diff 1.0.0 (make.fun's own line diff).
//
// Returns byte-for-byte the same patch as the reference vendor
// implementation, but faster. The reference spends its time in Myers's
// greedy search: ~D^2/2 (depth, diagonal) steps, each allocating two
// objects (a path and a component). This version removes every allocation
// from the hot loop:
//
//   * Lines are interned to integer ids (one shared Map), so the search
//     compares ints, never strings.
//   * The search keeps, per depth d, one Int32Array row V[d][k] = the
//     furthest old-line count reached on diagonal k (-1 = no path). No
//     path objects, no component lists; the rows are the snapshots the
//     reconstruction walks back through.
//   * The edit script is rebuilt by walking those rows backwards from
//     the first (d, k) that reaches both ends, re-applying the same
//     greedy rule (furthest into the old text; the deletion wins a tie).
//
// The patch itself (header, hunks, context, "%" lines) follows the
// reference's construction exactly.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A text's lines as integer ids; each line's string kept in linesById.
 * Two maps share one id counter: lines ending in "\n" and the last line
 * without one are distinct lines, so they intern separately and never
 * collide, and the lookup key is the segment itself (no string built). */
function tokenize(text, mapNL, mapNoNL, linesById, nextId) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const count = last + (parts[last] !== '' ? 1 : 0);
  const ids = new Int32Array(count);
  let n = 0;
  for (let i = 0; i < last; i++) {
    const seg = parts[i];
    let id = mapNL.get(seg);
    if (id === undefined) {
      id = nextId.value++;
      mapNL.set(seg, id);
      linesById.push(seg + '\n');
    }
    ids[n++] = id;
  }
  if (parts[last] !== '') {
    const seg = parts[last];
    let id = mapNoNL.get(seg);
    if (id === undefined) {
      id = nextId.value++;
      mapNoNL.set(seg, id);
      linesById.push(seg);
    }
    ids[n++] = id;
  }
  return ids;
}

/**
 * The edit-script runs of the middle region a[0..N) into b[0..M), as a flat
 * array [kind, count, kind, count, ...] in order. The runs are exactly the
 * reference's editRuns on the same token arrays: same greedy rule, same
 * tie-break, same snakes.
 */
function myersRuns(a, b) {
  const N = a.length;
  const M = b.length;
  // The d = 0 snake from (0, 0).
  let x0 = 0;
  while (x0 < N && x0 < M && a[x0] === b[x0]) x0++;
  if (N === 0 && M === 0) return [];
  if (x0 >= N && x0 >= M) return [KEEP, x0];
  // rows[d] is Int32Array(2d+1); index k+d holds the furthest old-line
  // count on diagonal k at depth d, or -1 when no path reaches it.
  const rows = [];
  const row0 = new Int32Array(1);
  row0[0] = x0;
  rows.push(row0);
  const maxD = N + M;
  let D = -1;
  let kFinal = 0;
  outer: for (let d = 1; d <= maxD; d++) {
    const prev = rows[d - 1];
    const cur = new Int32Array(2 * d + 1);
    rows.push(cur);
    // xRem for diagonal k is the xAdd of diagonal k-2, so it is carried
    // from the previous step instead of read again; at k = -d there is
    // no such path. Out of range means no path, as the reference's
    // undefined bestPath.
    let xAddPrev = -1;
    for (let k = -d; k <= d; k += 2) {
      const idx = k + d;
      const xRem = xAddPrev;
      const xAdd = k < d ? prev[idx] : -1;
      xAddPrev = xAdd;
      // A deletion needs an old line left; an insertion a new line left.
      const canRemove = xRem >= 0 && xRem < N;
      const canAdd = xAdd >= 0 && xAdd - k - 1 < M;
      if (!canRemove && !canAdd) {
        cur[idx] = -1;
        continue;
      }
      // Furthest into the old text wins; the deletion wins a tie. The
      // deletion reaches xRem+1 old lines, the insertion xAdd.
      let x;
      if (canRemove && (!canAdd || xRem + 1 >= xAdd)) x = xRem + 1;
      else x = xAdd;
      let y = x - k;
      // Follow every run of equal lines as far as it goes.
      while (x < N && y < M && a[x] === b[y]) {
        x++;
        y++;
      }
      cur[idx] = x;
      if (x >= N && y >= M) {
        D = d;
        kFinal = k;
        break outer;
      }
    }
  }
  if (D < 0) throw new Error('makefun-diff: the search ended without reaching both ends');
  // Walk the rows backwards from (D, kFinal) at (N, M), re-applying the
  // same greedy rule to find each step's previous diagonal, and emit the
  // step's edit plus the snake (kept lines) that followed it.
  const rev = []; // [kind, count, ...] in reverse order
  let d = D;
  let k = kFinal;
  let x = N;
  let y = M;
  while (d > 0) {
    const prev = rows[d - 1];
    const idx = k + d;
    const xRem = k > -d ? prev[idx - 2] : -1;
    const xAdd = k < d ? prev[idx] : -1;
    const canRemove = xRem >= 0 && xRem < N;
    const canAdd = xAdd >= 0 && xAdd - k - 1 < M;
    const takeDel = canRemove && (!canAdd || xRem + 1 >= xAdd);
    if (takeDel) {
      const xPrev = xRem;
      const yPrev = xRem - (k - 1);
      const keep = x - xPrev - 1;
      if (keep > 0) {
        rev.push(KEEP, keep);
      }
      rev.push(DELETE, 1);
      x = xPrev;
      y = yPrev;
      k = k - 1;
    } else {
      const xPrev = xAdd;
      const yPrev = xAdd - (k + 1);
      const keep = x - xPrev;
      if (keep > 0) {
        rev.push(KEEP, keep);
      }
      rev.push(INSERT, 1);
      x = xPrev;
      y = yPrev;
      k = k + 1;
    }
    d--;
  }
  if (x > 0) rev.push(KEEP, x);
  // Reverse and coalesce adjacent runs of the same kind.
  const runs = [];
  for (let i = rev.length - 2; i >= 0; i -= 2) {
    const kind = rev[i];
    const count = rev[i + 1];
    if (runs.length > 0 && runs[runs.length - 2] === kind) runs[runs.length - 1] += count;
    else runs.push(kind, count);
  }
  return runs;
}

/** makefun-diff 1.0.0's answer for one case's input { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const mapNL = new Map();
  const mapNoNL = new Map();
  const linesById = [];
  const nextId = { value: 0 };
  const a = tokenize(input.old, mapNL, mapNoNL, linesById, nextId);
  const b = tokenize(input.new, mapNL, mapNoNL, linesById, nextId);
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  // The full run list: kept prefix, the middle's runs, kept suffix.
  const mid = myersRuns(a.subarray(prefix, n - suffix), b.subarray(prefix, m - suffix));
  const runs = [];
  if (prefix > 0) runs.push(KEEP, prefix);
  for (let i = 0; i < mid.length; i++) runs.push(mid[i]);
  if (suffix > 0) runs.push(KEEP, suffix);

  // The change runs: each a stretch of deletions and insertions between
  // two kept lines, at old line o and new line p.
  const changes = []; // flat [o, p, dels, ins, ...]
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i += 2) {
    const kind = runs[i];
    const count = runs[i + 1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    const nc = changes.length;
    if (nc === 0 || changes[nc - 4] + changes[nc - 2] !== o || changes[nc - 3] + changes[nc - 1] !== p) {
      changes.push(o, p, 0, 0);
    }
    const base = changes.length - 4;
    if (kind === DELETE) {
      changes[base + 2] += count;
      o += count;
      deleted += count;
    } else {
      changes[base + 3] += count;
      p += count;
      inserted += count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  // Each pair is [firstChangeIdx, lastChangeIdx] into the flat changes.
  const CONTEXT = 3;
  const hunkPairs = [];
  for (let ci = 0; ci < changes.length; ci += 4) {
    if (hunkPairs.length > 0) {
      const lastPair = hunkPairs[hunkPairs.length - 1];
      const prevBase = lastPair[1];
      const prevEnd = changes[prevBase] + changes[prevBase + 2];
      if (changes[ci] - prevEnd <= 2 * CONTEXT) {
        lastPair[1] = ci;
        continue;
      }
    }
    hunkPairs.push([ci, ci]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunkPairs.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const [firstIdx, lastIdx] of hunkPairs) {
    const firstO = changes[firstIdx];
    const firstP = changes[firstIdx + 1];
    const lastBase = lastIdx;
    const lastO = changes[lastBase];
    const lastDels = changes[lastBase + 2];
    const lastP = changes[lastBase + 1];
    const lastIns = changes[lastBase + 3];
    const oldStart = Math.max(0, firstO - CONTEXT);
    const newStart = firstP - (firstO - oldStart);
    const after = Math.min(CONTEXT, n - (lastO + lastDels));
    const oldEnd = lastO + lastDels + after;
    const newEnd = lastP + lastIns + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = firstIdx; ci <= lastIdx; ci += 4) {
      const cO = changes[ci];
      const cP = changes[ci + 1];
      const cDels = changes[ci + 2];
      const cIns = changes[ci + 3];
      for (; at < cO; at++) {
        const line = linesById[a[at]];
        if (line.endsWith('\n')) out.push('=', line);
        else out.push('=', line, '\n%\n');
      }
      for (let j = 0; j < cDels; j++) {
        const line = linesById[a[cO + j]];
        if (line.endsWith('\n')) out.push('-', line);
        else out.push('-', line, '\n%\n');
      }
      for (let j = 0; j < cIns; j++) {
        const line = linesById[b[cP + j]];
        if (line.endsWith('\n')) out.push('+', line);
        else out.push('+', line, '\n%\n');
      }
      at = cO + cDels;
    }
    for (; at < oldEnd; at++) {
      const line = linesById[a[at]];
      if (line.endsWith('\n')) out.push('=', line);
      else out.push('=', line, '\n%\n');
    }
  }
  return out.join('');
}
