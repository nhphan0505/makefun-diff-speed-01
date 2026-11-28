'use strict';

const { setFlagsFromString } = require('node:v8');
setFlagsFromString('--no-incremental-marking --liftoff-only --wasm-tiering-budget=2147483647 --wasm-lazy-compilation');

const fs = require('node:fs');
const path = require('node:path');

const IN_OFFSET = 4390912;
const wasmBytes = fs.readFileSync(path.join(__dirname, 'engine.wasm'));
const wasmInst = new WebAssembly.Instance(new WebAssembly.Module(wasmBytes));
const { memory, processCasesJson, diffRawUtf8 } = wasmInst.exports;

let memBuf = memory.buffer;
let memU8 = new Uint8Array(memBuf);
let memNodeBuf = null;
let memNodeBacking = null;

function syncViews() {
  if (memory.buffer !== memBuf) {
    memBuf = memory.buffer;
    memU8 = new Uint8Array(memBuf);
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
// Exact UTF-16 JavaScript Fallback (handles lone surrogates, \uXXXX, >60k lines)
// ============================================================================
function tokenizeUtf16(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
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
  let matchedCount = 0;
  let matchX = null;
  let matchY = null;

  if (N > 0 && M > 0) {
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
    const ib = new Int32Array(M).fill(-1);
    let bMatchable = 0;
    for (let j = 0; j < M; j++) {
      const id = map.get(bFull[pre + j]);
      if (id !== undefined) {
        ib[j] = id;
        cntB[id]++;
        bMatchable++;
      }
    }

    if (bMatchable > 0) {
      const occStart = new Int32Array(nextId + 1);
      for (let v = 0; v < nextId; v++) occStart[v + 1] = occStart[v] + cntB[v];
      const occHi = new Int32Array(occStart);
      const occB = new Int32Array(bMatchable);
      for (let j = 0; j < M; j++) {
        const id = ib[j];
        if (id >= 0) occB[occHi[id]++] = j;
      }
      for (let v = 0; v < nextId; v++) occHi[v] = occStart[v];

      // Upper bound via unique-token LIS + gap slides + greedy 2-ptr
      const maxL = Math.min(N, M);
      const tailsJ = new Int32Array(maxL + 2);
      const fHead = new Int32Array(maxL + 2);
      const fTail = new Int32Array(maxL + 2);
      let cap = Math.max(1024, (N + M) * 2);
      let nodeI = new Int32Array(cap);
      let nodeJ = new Int32Array(cap);
      let nodeP = new Int32Array(cap);
      let nodeNext = new Int32Array(cap);

      let uLen = 0;
      let uNodes = 0;
      tailsJ[0] = -1;
      fHead[0] = -1;
      for (let i = 0; i < N; i++) {
        const id = ia[i];
        if (cntA[id] === 1 && cntB[id] === 1) {
          const j = occB[occStart[id]];
          let l;
          if (j > tailsJ[uLen]) {
            l = ++uLen;
            tailsJ[l] = j;
          } else {
            let lo = 1;
            let hi = uLen;
            while (lo < hi) {
              const mid = (lo + hi) >>> 1;
              if (tailsJ[mid] >= j) hi = mid;
              else lo = mid + 1;
            }
            l = lo;
            tailsJ[l] = j;
          }
          nodeI[uNodes] = i;
          nodeJ[uNodes] = j;
          nodeP[uNodes] = fHead[l - 1];
          fHead[l] = uNodes++;
        }
      }

      let matched = uLen;
      if (uLen > 0) {
        const ux = new Int32Array(uLen);
        const uy = new Int32Array(uLen);
        let cur = fHead[uLen];
        for (let k = uLen - 1; k >= 0; k--) {
          ux[k] = nodeI[cur];
          uy[k] = nodeJ[cur];
          cur = nodeP[cur];
        }
        let ax = 0;
        let ay = 0;
        for (let k = 0; k <= uLen; k++) {
          const nx = k < uLen ? ux[k] : N;
          const ny = k < uLen ? uy[k] : M;
          while (ax < nx && ay < ny && ia[ax] === ib[ay]) {
            ax++;
            ay++;
            matched++;
          }
          let sx = nx;
          let sy = ny;
          while (sx > ax && sy > ay && ia[sx - 1] === ib[sy - 1]) {
            sx--;
            sy--;
            matched++;
          }
          ax = nx + 1;
          ay = ny + 1;
        }
      }
      if (matched < N >>> 2) {
        let gx = 0;
        let gy = 0;
        let gm = 0;
        while (gx < N && gy < M) {
          if (ia[gx] === ib[gy]) {
            gm++;
            gx++;
            gy++;
          } else if (N - gx > M - gy) gx++;
          else gy++;
        }
        if (gm > matched) matched = gm;
      }
      const D_ub = N + M - 2 * matched;

      const uAfwd = new Int32Array(N + 1);
      const uBfwd = new Int32Array(M + 1);
      for (let i = 0; i < N; i++) uAfwd[i + 1] = uAfwd[i] + (cntB[ia[i]] === 0 ? 1 : 0);
      for (let j = 0; j < M; j++) uBfwd[j + 1] = uBfwd[j] + (ib[j] === -1 ? 1 : 0);
      const UA0 = uAfwd[N];
      const UB0 = uBfwd[M];
      const MA = N - UA0;
      const MB = M - UB0;
      const C = MA - MB;
      const S = D_ub - (UA0 + UB0);

      const limL = Math.min(MA, MB);
      tailsJ[0] = -1;
      for (let l = 1; l <= limL + 1; l++) {
        tailsJ[l] = M + 1;
        fHead[l] = -1;
      }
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

      for (let i = 0; i < N; i++) {
        const id = ia[i];
        const c = cntB[id];
        if (c === 0) continue;
        const uAi = uAfwd[i];
        const mx = i - uAi;
        const twoMxMinusC = 2 * mx - C;
        const min2My = twoMxMinusC - S;
        const max2My = twoMxMinusC + S;

        const sIdx = occStart[id];
        const eIdx = occStart[id + 1];
        let hiPtr = occHi[id];
        while (hiPtr < eIdx && (occB[hiPtr] - uBfwd[occB[hiPtr]]) * 2 <= max2My) hiPtr++;
        occHi[id] = hiPtr;

        let hiBound = Lcur + 1;
        for (let p = hiPtr - 1; p >= sIdx && hiBound >= 1; p--) {
          let j = occB[p];
          const uBj = uBfwd[j];
          const my = j - uBj;
          if (my * 2 < min2My) break;

          const remDiff = C - (mx - my);
          const lbBwd = (UA0 - uAi) + (UB0 - uBj) + (remDiff >= 0 ? remDiff : -remDiff);
          const numMin = i + j + lbBwd - D_ub;
          const lMin = numMin <= 0 ? 1 : 1 + ((numMin + 1) >> 1);
          if (lMin > hiBound || tailsJ[lMin - 1] >= j) continue;

          let l;
          if (hiBound > Lcur && j > tailsJ[Lcur]) {
            l = ++Lcur;
          } else {
            const preDiff = mx - my;
            const lbFwd = uAi + uBj + (preDiff >= 0 ? preDiff : -preDiff);
            let hi = 1 + ((i + j - lbFwd) >> 1);
            if (hi > Lcur) hi = Lcur;
            if (hi > hiBound) hi = hiBound;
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
          while (p > sIdx) {
            const jNext = occB[p - 1];
            if (jNext <= prevTail) break;
            if ((jNext - uBfwd[jNext]) * 2 < min2My) break;
            j = jNext;
            p--;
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
      }

      if (Lcur > 0) {
        matchedCount = Lcur;
        matchX = new Int32Array(Lcur);
        matchY = new Int32Array(Lcur);
        let cur = fHead[Lcur];
        for (let k = Lcur - 1; k >= 0; k--) {
          matchX[k] = nodeI[cur];
          matchY[k] = nodeJ[cur];
          cur = nodeP[cur];
        }
      }
    }
  }

  const cO = [];
  const cP = [];
  const cD = [];
  const cI = [];
  let cx = 0;
  let cy = 0;
  let deleted = 0;
  let inserted = 0;
  for (let k = 0; k < matchedCount; k++) {
    const mx = matchX[k];
    const my = matchY[k];
    const d = mx - cx;
    const ins = my - cy;
    if (d > 0 || ins > 0) {
      cO.push(pre + cx);
      cP.push(pre + cy);
      cD.push(d);
      cI.push(ins);
      deleted += d;
      inserted += ins;
    }
    cx = mx + 1;
    cy = my + 1;
  }
  if (N - cx > 0 || M - cy > 0) {
    cO.push(pre + cx);
    cP.push(pre + cy);
    cD.push(N - cx);
    cI.push(M - cy);
    deleted += N - cx;
    inserted += M - cy;
  }

  const numChanges = cO.length;
  if (numChanges === 0) {
    return `makefun-diff/1 old=${nFull} new=${mFull} hunks=0 deleted=0 inserted=0\n`;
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
    let nbuf = getNodeBuf();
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

module.exports = { r: runSingle, f: runFallback };
