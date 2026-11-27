// A fast drop-in for makefun-diff 1.0.0: the same patch for { old, new }, computed
// with integer line ids and a flat Myers V-table with exact traceback.
//
// The reference (makefun-diff 1.0.0, derived from jsdiff 9.0.0) spends its time
// building one path object per diagonal per edit depth, each with a linked list
// of components, and comparing line strings in every snake step. This module
// does the same greedy search, with the same rule and the same tie-break, but:
//   - every distinct line becomes one small integer id (one Map lookup per
//     line), so the search compares ints in Int32Arrays instead of strings;
//   - the search keeps one flat Int32Array, row d at offset d*d, holding the
//     furthest old-line count per diagonal, and no object per step; the buffer
//     is kept between cases, so no row is ever allocated twice. The edit
//     script is recovered by walking the stored rows back from the end,
//     re-applying the forward choice (deletion wins a tie) at each depth;
//   - the middle sections are copied once with sentinel ends (-1 for the old
//     text, -2 for the new), so a snake is one equality loop with no bounds
//     checks, and a diagonal with no path is stored as -2, which the folded
//     candidate checks treat as no candidate without extra branches.
//
// The greedy rule, as the reference states it: common prefix, then common
// suffix of what is left; between them Myers's greedy search from the first
// lines, keeping on each diagonal the path reaching furthest into the old
// text, taking the deletion when a deletion and an insertion reach the same
// point, never moving past either text's end, pruning no edge diagonal, and
// following every run of equal lines as far as it goes; the first path to
// reach both ends is the script.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;
/** A diagonal with no path at its depth. Stored as -2 so that the deletion's
 * candidate (its value plus one) reads -1, the mark for no candidate. */
const DEAD = -2;

/** The V-table buffer, kept between cases so it is allocated once. Row d
 * lives at flat[d*d .. d*d + 2d], diagonal k at d*d + k + d. */
let flatBuf = null;
let flatCap = 0;

/**
 * One text's lines as integer ids, plus the split parts for output.
 * Lines are cut after every '\n' (the only separator); a last line with no
 * '\n' is a line too. Two lines are equal only when they are the same code
 * units, newline or its absence included, so a line's id is its part's id
 * times two plus one when it ends in '\n' (only the last line can lack it).
 */
function tokenize(text, parts) {
  const split = text.split('\n');
  const last = split.length - 1;
  const hasLast = split[last] !== '';
  const n = last + (hasLast ? 1 : 0);
  const ids = new Int32Array(n);
  for (let i = 0; i < last; i++) {
    let p = parts.get(split[i]);
    if (p === undefined) {
      p = parts.size;
      parts.set(split[i], p);
    }
    ids[i] = (p << 1) | 1;
  }
  if (hasLast) {
    let p = parts.get(split[last]);
    if (p === undefined) {
      p = parts.size;
      parts.set(split[last], p);
    }
    ids[last] = p << 1;
  }
  return { ids, split };
}

/**
 * The runs of the edit script of a into b, [{ kind, count }] in order, by
 * the greedy rule above. a and b are the middle sections, after the common
 * prefix and suffix were taken off, each copied with a sentinel end (a[N] is
 * -1, b[M] is -2, so no line id ever equals a sentinel); N and M are their
 * true lengths.
 */
function myersRuns(a, b, N, M) {
  let flat = flatBuf;
  let cap = flatCap;
  if (flat === null) {
    cap = 4096;
    flat = new Int32Array((cap + 1) * (cap + 1));
    flatBuf = flat;
    flatCap = cap;
  }
  // Depth 0: the snake from the first lines.
  let x = 0;
  while (a[x] === b[x]) x++;
  flat[0] = x;
  let D = -1;
  let kF = 0;
  if (x >= N && x >= M) {
    D = 0;
  } else {
    outer: for (let d = 1; ; d++) {
      if (d > cap) {
        const ncap = cap * 2 + 1;
        const grown = new Int32Array((ncap + 1) * (ncap + 1));
        grown.set(flat);
        flat = grown;
        cap = ncap;
        flatBuf = flat;
        flatCap = cap;
      }
      const base = d * d;
      const pbase = (d - 1) * (d - 1);
      const w = 2 * d;
      // Diagonal k = -d: insertion only, from row d-1's diagonal k+1.
      {
        const px = flat[pbase];
        let xIns = px;
        if (px + d > M) xIns = -1;
        if (xIns >= 0) {
          let xx = xIns;
          let y = xx + d;
          while (a[xx] === b[y]) {
            xx++;
            y++;
          }
          flat[base] = xx;
          if (xx >= N && y >= M) {
            D = d;
            kF = -d;
            break outer;
          }
        } else flat[base] = DEAD;
      }
      // Diagonals -d < k < d: the deletion's candidate reaches one old line
      // past row d-1's diagonal k-1, the insertion's reaches row d-1's
      // diagonal k+1 without moving in the old text; a move past either
      // text's end is no candidate, and the deletion wins when both reach
      // one point.
      let rp1 = pbase;
      let rp2 = pbase + 2;
      let rc = base + 2;
      for (let k = -d + 2; k <= d - 2; k += 2) {
        const px1 = flat[rp1];
        const px2 = flat[rp2];
        let xDel = px1 + 1;
        if (xDel > N) xDel = -1;
        let xIns = px2;
        if (px2 - k > M) xIns = -1;
        let xx;
        if (xDel >= 0 && (xIns < 0 || xDel >= xIns)) xx = xDel;
        else if (xIns >= 0) xx = xIns;
        else {
          flat[rc] = DEAD;
          rp1 += 2;
          rp2 += 2;
          rc += 2;
          continue;
        }
        let y = xx - k;
        while (a[xx] === b[y]) {
          xx++;
          y++;
        }
        flat[rc] = xx;
        if (xx >= N && y >= M) {
          D = d;
          kF = k;
          break outer;
        }
        rp1 += 2;
        rp2 += 2;
        rc += 2;
      }
      // Diagonal k = d: deletion only, from row d-1's diagonal k-1.
      {
        const px = flat[pbase + w - 2];
        let xDel = px + 1;
        if (xDel > N) xDel = -1;
        if (xDel >= 0) {
          let xx = xDel;
          let y = xx - d;
          while (a[xx] === b[y]) {
            xx++;
            y++;
          }
          flat[base + w] = xx;
          if (xx >= N && y >= M) {
            D = d;
            kF = d;
            break outer;
          }
        } else flat[base + w] = DEAD;
      }
    }
  }

  // Walk the stored rows back from the end, re-applying the forward choice
  // at each depth: the snake back to the edit step is kept lines, then the
  // one edit itself, then the path continues on the diagonal it came from.
  const rev = [];
  const push = (kind, count) => {
    if (count <= 0) return;
    const last = rev[rev.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else rev.push({ kind, count });
  };
  let cx = N;
  let k = kF;
  for (let d = D; d >= 1; d--) {
    const pbase = (d - 1) * (d - 1);
    const j = k + d;
    const px1 = j >= 2 ? flat[pbase + j - 2] : DEAD;
    const px2 = j <= 2 * d - 2 ? flat[pbase + j] : DEAD;
    let xDel = px1 + 1;
    if (xDel > N) xDel = -1;
    let xIns = px2;
    if (px2 - k > M) xIns = -1;
    const isDel = xDel >= 0 && (xIns < 0 || xDel >= xIns);
    const xEdit = isDel ? xDel : xIns;
    push(KEEP, cx - xEdit);
    if (isDel) {
      push(DELETE, 1);
      cx = xEdit - 1;
      k = k - 1;
    } else {
      push(INSERT, 1);
      cx = xEdit;
      k = k + 1;
    }
  }
  push(KEEP, cx);
  rev.reverse();
  return rev;
}

/** One patch line's pieces: its op, the line, a newline, and '%' on a line of its own when the line had none. */
function pushLine(out, op, split, at) {
  if (at < split.length - 1) out.push(op, split[at], '\n');
  else out.push(op, split[at], '\n%\n');
}

/** makefun-diff 1.0.0's answer for one case's input, computed faster. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const parts = new Map();
  const A = tokenize(input.old, parts);
  const B = tokenize(input.new, parts);
  const a = A.ids;
  const b = B.ids;
  const n = a.length;
  const m = b.length;
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  // The middle sections, copied with sentinel ends so the snakes need no bounds checks.
  const midN = n - suffix - prefix;
  const midM = m - suffix - prefix;
  const ma = new Int32Array(midN + 1);
  ma.set(a.subarray(prefix, n - suffix));
  ma[midN] = -1;
  const mb = new Int32Array(midM + 1);
  mb.set(b.subarray(prefix, m - suffix));
  mb[midM] = -2;
  const runs = myersRuns(ma, mb, midN, midM);
  if (prefix > 0) runs.unshift({ kind: KEEP, count: prefix });
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) pushLine(out, '=', A.split, at);
      for (let i = 0; i < c.dels; i++) pushLine(out, '-', A.split, c.o + i);
      for (let i = 0; i < c.ins; i++) pushLine(out, '+', B.split, c.p + i);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) pushLine(out, '=', A.split, at);
  }
  return out.join('');
}
