'use strict';

const { setFlagsFromString } = require('node:v8');
setFlagsFromString('--no-incremental-marking --liftoff-only --wasm-tiering-budget=2147483647 --wasm-lazy-compilation');

const fs = require('node:fs');
const path = require('node:path');

const IN_OFFSET = 5963776;
const wasmBytes = fs.readFileSync(path.join(__dirname, 'engine.wasm'));
const wasmInst = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes));
const { memory, diffRawUtf8 } = wasmInst.exports;

let memBuf = memory.buffer;
let memNodeBuf = null;
let memNodeBacking = null;

function syncViews() {
  if (memory.buffer !== memBuf) {
    memBuf = memory.buffer;
  }
}

function getNodeBuf() {
  syncViews();
  if (memNodeBacking !== memBuf) {
    memNodeBacking = memBuf;
    memNodeBuf = Buffer.from(memBuf);
  }
  return memNodeBuf;
}

function ensureBytes(needed) {
  if (needed > memory.buffer.byteLength) {
    const pages = ((needed - memory.buffer.byteLength + 65535) >>> 16) + 4;
    memory.grow(pages);
  }
  syncViews();
}

// ============================================================================
// Exact UTF-16 JavaScript Fallback (Kadane-Phi + Local Theorem-L Pareto-LIS)
// Handles lone UTF-16 surrogates, \uXXXX / \/ escapes, and >60,000-line inputs.
// ============================================================================
function tokenizeUtf16(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

function solveSubUtf16(ia, a0, a1, ib, b0, b1, pre, cO, cP, cD, cI) {
  while (a0 < a1 && b0 < b1 && ia[a0] === ib[b0]) {
    a0++;
    b0++;
  }
  const sn = a1 - a0;
  const sm = b1 - b0;
  if (sn === 0 || sm === 0) {
    if (sn > 0 || sm > 0) {
      cO.push(pre + a0);
      cP.push(pre + b0);
      cD.push(sn);
      cI.push(sm);
    }
    return;
  }
  if (sn === 1) {
    const target = ia[a0];
    let hit = -1;
    for (let y = b0 + 1; y < b1; y++) {
      if (ib[y] === target) {
        hit = y;
        break;
      }
    }
    if (hit < 0) {
      cO.push(pre + a0);
      cP.push(pre + b0);
      cD.push(1);
      cI.push(sm);
    } else {
      cO.push(pre + a0);
      cP.push(pre + b0);
      cD.push(0);
      cI.push(hit - b0);
      if (b1 > hit + 1) {
        cO.push(pre + a0 + 1);
        cP.push(pre + hit + 1);
        cD.push(0);
        cI.push(b1 - hit - 1);
      }
    }
    return;
  }
  if (sm === 1) {
    const target = ib[b0];
    let hit = -1;
    if (target >= 0) {
      for (let x = a0 + 1; x < a1; x++) {
        if (ia[x] === target) {
          hit = x;
          break;
        }
      }
    }
    if (hit < 0) {
      cO.push(pre + a0);
      cP.push(pre + b0);
      cD.push(sn);
      cI.push(1);
    } else {
      cO.push(pre + a0);
      cP.push(pre + b0);
      cD.push(hit - a0);
      cI.push(0);
      if (a1 > hit + 1) {
        cO.push(pre + hit + 1);
        cP.push(pre + b0 + 1);
        cD.push(a1 - hit - 1);
        cI.push(0);
      }
    }
    return;
  }

  const map = new Map();
  let nextId = 0;
  const locA = new Int32Array(sn);
  const cntA = new Int32Array(sn + 1);
  for (let i = 0; i < sn; i++) {
    const gId = ia[a0 + i];
    let lid = map.get(gId);
    if (lid === undefined) {
      lid = nextId++;
      map.set(gId, lid);
    }
    locA[i] = lid;
    cntA[lid]++;
  }

  const cntB = new Int32Array(nextId);
  const locB = new Int32Array(sm).fill(-1);
  let bMatch = 0;
  for (let j = 0; j < sm; j++) {
    const gId = ib[b0 + j];
    if (gId >= 0) {
      const lid = map.get(gId);
      if (lid !== undefined) {
        locB[j] = lid;
        cntB[lid]++;
        bMatch++;
      }
    }
  }
  if (bMatch === 0) {
    cO.push(pre + a0);
    cP.push(pre + b0);
    cD.push(sn);
    cI.push(sm);
    return;
  }

  const occStart = new Int32Array(nextId + 1);
  let MA = 0;
  for (let v = 0; v < nextId; v++) {
    occStart[v + 1] = occStart[v] + cntB[v];
    if (cntB[v] > 0) MA += cntA[v];
  }
  const occHi = new Int32Array(occStart);
  const occJ = new Int32Array(bMatch);
  const occMy = new Int32Array(bMatch);
  let myCnt = 0;
  for (let j = 0; j < sm; j++) {
    const lid = locB[j];
    if (lid >= 0) {
      const pos = occHi[lid]++;
      occJ[pos] = j;
      occMy[pos] = myCnt++;
    }
  }
  const MB = bMatch;
  for (let v = 0; v < nextId; v++) occHi[v] = occStart[v];

  let matched = 0;
  {
    let gx = 0;
    let gy = 0;
    while (gx < sn && gy < sm) {
      if (locA[gx] === locB[gy]) {
        matched++;
        gx++;
        gy++;
      } else if (sn - gx > sm - gy) gx++;
      else gy++;
    }
  }
  const C = MA - matched;
  const S = MB - matched;

  const limL = Math.min(MA, MB);
  const tailsJ = new Int32Array(limL + 2).fill(sm + 1);
  const fHead = new Int32Array(limL + 2).fill(-1);
  const fTail = new Int32Array(limL + 2).fill(-1);
  tailsJ[0] = -1;

  let cap = Math.max(256, (sn + sm) * 2);
  let nodeI = new Int32Array(cap);
  let nodeJ = new Int32Array(cap);
  let nodeP = new Int32Array(cap);
  let nodeNext = new Int32Array(cap);
  nodeI[0] = -1;
  nodeJ[0] = -1;
  nodeP[0] = -1;
  nodeNext[0] = -1;
  fHead[0] = 0;
  fTail[0] = 0;
  let nodeCount = 1;
  let Lcur = 0;

  const growNodes = () => {
    cap *= 2;
    const nI = new Int32Array(cap);
    const nJ = new Int32Array(cap);
    const nP = new Int32Array(cap);
    const nN = new Int32Array(cap);
    nI.set(nodeI);
    nJ.set(nodeJ);
    nP.set(nodeP);
    nN.set(nodeNext);
    nodeI = nI;
    nodeJ = nJ;
    nodeP = nP;
    nodeNext = nN;
  };

  let mx = 0;
  for (let i = 0; i < sn; i++) {
    const lid = locA[i];
    const c = cntB[lid];
    if (c === 0) continue;
    const minMy = mx - C;
    const maxMy = mx + S;

    const sIdx = occStart[lid];
    const eIdx = occStart[lid + 1];
    let hiPtr = occHi[lid];
    while (hiPtr < eIdx && occMy[hiPtr] <= maxMy) hiPtr++;
    occHi[lid] = hiPtr;

    let hiBound = Lcur + 1;
    for (let p = hiPtr - 1; p >= sIdx && hiBound >= 1; p--) {
      let j = occJ[p];
      const my = occMy[p];
      if (my < minMy) break;

      let lMin = Math.max(1, 1 + mx - C, 1 + my - S);
      if (lMin > hiBound || tailsJ[lMin - 1] >= j) continue;

      let l;
      if (hiBound > Lcur && j > tailsJ[Lcur]) {
        l = ++Lcur;
      } else {
        let hi = Math.min(Lcur, hiBound, 1 + (mx < my ? mx : my));
        let lo = lMin;
        if (lo > hi) continue;
        while (lo < hi) {
          const mid = (lo + hi) >>> 1;
          if (tailsJ[mid] >= j) hi = mid;
          else lo = mid + 1;
        }
        l = lo;
      }

      const prevTail = tailsJ[l - 1];
      while (p > sIdx && occJ[p - 1] > prevTail && occMy[p - 1] >= minMy) {
        j = occJ[--p];
      }
      hiBound = l - 1;

      if (tailsJ[l] <= j) continue;
      tailsJ[l] = j;

      let pIdx = fHead[l - 1];
      while (nodeJ[pIdx] >= j) pIdx = nodeNext[pIdx];
      if (nodeCount === cap) growNodes();
      const idx = nodeCount++;
      nodeI[idx] = i;
      nodeJ[idx] = j;
      nodeP[idx] = pIdx;
      nodeNext[idx] = -1;
      if (fHead[l] === -1) {
        fHead[l] = idx;
        fTail[l] = idx;
      } else {
        nodeNext[fTail[l]] = idx;
        fTail[l] = idx;
      }
    }
    mx++;
  }

  let cx = 0;
  let cy = 0;
  if (Lcur > 0) {
    const mX = new Int32Array(Lcur);
    const mY = new Int32Array(Lcur);
    let cur = fHead[Lcur];
    for (let k = Lcur - 1; k >= 0; k--) {
      mX[k] = nodeI[cur];
      mY[k] = nodeJ[cur];
      cur = nodeP[cur];
    }
    for (let k = 0; k < Lcur; k++) {
      const d = mX[k] - cx;
      const ins = mY[k] - cy;
      if (d > 0 || ins > 0) {
        cO.push(pre + a0 + cx);
        cP.push(pre + b0 + cy);
        cD.push(d);
        cI.push(ins);
      }
      cx = mX[k] + 1;
      cy = mY[k] + 1;
    }
  }
  if (sn - cx > 0 || sm - cy > 0) {
    cO.push(pre + a0 + cx);
    cP.push(pre + b0 + cy);
    cD.push(sn - cx);
    cI.push(sm - cy);
  }
}

function diffUtf16(oldStr, newStr) {
  const aFull = tokenizeUtf16(oldStr);
  const bFull = tokenizeUtf16(newStr);
  const nFull = aFull.length;
  const mFull = bFull.length;

  let pre = 0;
  while (pre < nFull && pre < mFull && aFull[pre] === bFull[pre]) pre++;
  let suf = 0;
  while (
    suf < nFull - pre &&
    suf < mFull - pre &&
    aFull[nFull - 1 - suf] === bFull[mFull - 1 - suf]
  ) {
    suf++;
  }

  const N = nFull - pre - suf;
  const M = mFull - pre - suf;
  const cO = [];
  const cP = [];
  const cD = [];
  const cI = [];

  if (N === 0 || M === 0) {
    if (N > 0 || M > 0) {
      cO.push(pre);
      cP.push(pre);
      cD.push(N);
      cI.push(M);
    }
  } else {
    const map = new Map();
    let nextId = 0;
    const ia = new Int32Array(N);
    const cntA = new Int32Array(N + 1);
    for (let i = 0; i < N; i++) {
      const s = aFull[pre + i];
      let id = map.get(s);
      if (id === undefined) {
        id = nextId++;
        map.set(s, id);
      }
      ia[i] = id;
      cntA[id]++;
    }

    const cntB = new Int32Array(nextId);
    const posB = new Int32Array(nextId);
    const ib = new Int32Array(M).fill(-1);
    let bMatchable = 0;
    for (let j = 0; j < M; j++) {
      const id = map.get(bFull[pre + j]);
      if (id !== undefined) {
        ib[j] = id;
        cntB[id]++;
        posB[id] = j;
        bMatchable++;
      }
    }

    if (bMatchable === 0) {
      cO.push(pre);
      cP.push(pre);
      cD.push(N);
      cI.push(M);
    } else {
      // Unique (1,1)-LIS + 2-Sided Kadane-Phi Certification
      const tails = new Int32Array(Math.min(N, M) + 2);
      const fHead = new Int32Array(Math.min(N, M) + 2).fill(-1);
      const prevU = new Int32Array(N).fill(-1);
      let uLen = 0;
      tails[0] = -1;
      for (let i = 0; i < N; i++) {
        const id = ia[i];
        if (cntA[id] === 1 && cntB[id] === 1) {
          const j = posB[id];
          let lo;
          if (j > tails[uLen]) {
            lo = ++uLen;
          } else {
            lo = 1;
            let hi = uLen;
            while (lo < hi) {
              const mid = (lo + hi) >>> 1;
              if (tails[mid] >= j) hi = mid;
              else lo = mid + 1;
            }
          }
          tails[lo] = j;
          prevU[i] = fHead[lo - 1];
          fHead[lo] = i;
        }
      }

      if (uLen === 0) {
        solveSubUtf16(ia, 0, N, ib, 0, M, pre, cO, cP, cD, cI);
      } else {
        const ux = new Int32Array(uLen);
        const uy = new Int32Array(uLen);
        const mB8 = new Uint8Array(N);
        const mA8 = new Uint8Array(M);
        let cur = fHead[uLen];
        for (let k = uLen - 1; k >= 0; k--) {
          ux[k] = cur;
          const j = posB[ia[cur]];
          uy[k] = j;
          mB8[cur] = 2;
          mA8[j] = 2;
          cur = prevU[cur];
        }

        let ax = 0;
        let ay = 0;
        for (let k = 0; k <= uLen; k++) {
          const nx = k < uLen ? ux[k] : N;
          const ny = k < uLen ? uy[k] : M;
          while (ax < nx && ay < ny && ia[ax] === ib[ay]) {
            mB8[ax++] = 1;
            mA8[ay++] = 1;
          }
          let sx = nx;
          let sy = ny;
          while (sx > ax && sy > ay && ia[sx - 1] === ib[sy - 1]) {
            mB8[--sx] = 1;
            mA8[--sy] = 1;
          }
          while (ax < sx && ay < sy) {
            if (ia[ax] === ib[ay]) {
              mB8[ax++] = 1;
              mA8[ay++] = 1;
            } else if (sx - ax > sy - ay) ax++;
            else ay++;
          }
          ax = nx + 1;
          ay = ny + 1;
        }

        const badA = new Uint8Array(N);
        for (let i = 0, h = 0; i < N; i++) {
          if (h > 0) badA[i] = 1;
          const t = mB8[i];
          if (t === 0) {
            if (cntB[ia[i]] > 0) {
              mB8[i] = 3;
              h++;
            }
          } else if (t === 2 && h > 0) h--;
        }
        for (let i = N - 1, h = 0; i >= 0; i--) {
          if (h > 0) badA[i] = 1;
          const t = mB8[i];
          if (t === 3) h++;
          else if (t === 2 && h > 0) h--;
        }

        const badB = new Uint8Array(M);
        for (let j = 0, h = 0; j < M; j++) {
          if (h > 0) badB[j] = 1;
          const t = mA8[j];
          if (t === 0) {
            if (ib[j] >= 0) {
              mA8[j] = 3;
              h++;
            }
          } else if (t === 2 && h > 0) h--;
        }
        for (let j = M - 1, h = 0; j >= 0; j--) {
          if (h > 0) badB[j] = 1;
          const t = mA8[j];
          if (t === 3) h++;
          else if (t === 2 && h > 0) h--;
        }

        let px = 0;
        let py = 0;
        for (let k = 0; k < uLen; k++) {
          const x = ux[k];
          const y = uy[k];
          if (badA[x] === 0 || badB[y] === 0) {
            solveSubUtf16(ia, px, x, ib, py, y, pre, cO, cP, cD, cI);
            px = x + 1;
            py = y + 1;
          }
        }
        solveSubUtf16(ia, px, N, ib, py, M, pre, cO, cP, cD, cI);
      }
    }
  }

  const numChanges = cO.length;
  if (numChanges === 0) {
    return `makefun-diff/1 old=${nFull} new=${mFull} hunks=0 deleted=0 inserted=0\n`;
  }
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < numChanges; i++) {
    deleted += cD[i];
    inserted += cI[i];
  }
  const hStart = [0];
  const hEnd = [0];
  for (let idx = 1; idx < numChanges; idx++) {
    const prev = hEnd[hEnd.length - 1];
    if (cO[idx] - (cO[prev] + cD[prev]) <= 6) hEnd[hEnd.length - 1] = idx;
    else {
      hStart.push(idx);
      hEnd.push(idx);
    }
  }
  const written = (op, line) => (line.endsWith('\n') ? op + line : op + line + '\n%\n');
  const out = [
    `makefun-diff/1 old=${nFull} new=${mFull} hunks=${hStart.length} deleted=${deleted} inserted=${inserted}\n`,
  ];
  for (let h = 0; h < hStart.length; h++) {
    const f = hStart[h];
    const l = hEnd[h];
    const oldStart = Math.max(0, cO[f] - 3);
    const newStart = cP[f] - (cO[f] - oldStart);
    const after = Math.min(3, nFull - (cO[l] + cD[l]));
    const oldEnd = cO[l] + cD[l] + after;
    const newEnd = cP[l] + cI[l] + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let idx = f; idx <= l; idx++) {
      const co = cO[idx];
      const cp = cP[idx];
      const cd = cD[idx];
      const ci = cI[idx];
      for (; at < co; at++) out.push(written('=', aFull[at]));
      for (let i = 0; i < cd; i++) out.push(written('-', aFull[co + i]));
      for (let i = 0; i < ci; i++) out.push(written('+', bFull[cp + i]));
      at = co + cd;
    }
    for (; at < oldEnd; at++) out.push(written('=', aFull[at]));
  }
  return out.join('');
}

// ============================================================================
// Single-case API for solve.js: runSingle(input)
// ============================================================================
function runSingle(input) {
  if (
    input === null ||
    typeof input !== 'object' ||
    typeof input.old !== 'string' ||
    typeof input.new !== 'string'
  ) {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldStr = input.old;
  const newStr = input.new;

  if (oldStr === newStr) {
    let n = 0;
    const len = oldStr.length;
    if (len > 0) {
      let idx = -1;
      while ((idx = oldStr.indexOf('\n', idx + 1)) !== -1) n++;
      if (oldStr.charCodeAt(len - 1) !== 10) n++;
    }
    return `makefun-diff/1 old=${n} new=${n} hunks=0 deleted=0 inserted=0\n`;
  }

  if (
    oldStr.length + newStr.length <= 16_000_000 &&
    oldStr.isWellFormed() &&
    newStr.isWellFormed()
  ) {
    const maxOld = oldStr.length * 3;
    const maxNew = newStr.length * 3;
    ensureBytes(IN_OFFSET + maxOld + maxNew + 65536);
    const nbuf = getNodeBuf();
    const oldLen = nbuf.utf8Write(oldStr, IN_OFFSET, maxOld);
    const newPtr = (IN_OFFSET + oldLen + 32) & ~15;
    const newLen = nbuf.utf8Write(newStr, newPtr, maxNew);
    const outPtr = (newPtr + newLen + 64) & ~15;
    ensureBytes(outPtr + oldLen + newLen + 65536);
    const outLen = diffRawUtf8(IN_OFFSET, oldLen, newPtr, newLen, outPtr);
    if (outLen >= 0) {
      return getNodeBuf().utf8Slice(outPtr, outPtr + outLen);
    }
  }

  return diffUtf16(oldStr, newStr);
}

function runFallback(rawJson, outFile) {
  const cases = JSON.parse(rawJson);
  const answers = new Array(cases.length);
  for (let i = 0; i < cases.length; i++) {
    answers[i] = runSingle(cases[i].input);
  }
  fs.writeFileSync(outFile, JSON.stringify(answers), { mode: 0o644 });
}

module.exports = { r: runSingle, f: runFallback, u: diffUtf16 };
