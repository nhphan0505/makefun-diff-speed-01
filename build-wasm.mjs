// Builds engine.wasm: Zero-Copy Bitmask-Draining SIMD128 JSON/UTF-8 Line Scanner +
// Interleaved 8B L2 Epoch Hash Table + 64B SIMD Contiguous Block-Sync +
// Exact 2-Sided L1-u8 Kadane-Phi Bridge Certification + Local Theorem-L Pareto-LIS +
// Direct SIMD128 Wild-Copy Patch Emitter.
// Pure Node.js WebAssembly bytecode compiler with zero external dependencies.

import { writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';

const I32 = 0x7f;
const I64 = 0x7e;
const V128 = 0x7b;
const VOID = 0x40;

function uleb(v) {
  const out = [];
  v >>>= 0;
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    out.push(b);
  } while (v !== 0);
  return out;
}

function sleb(v) {
  const out = [];
  v |= 0;
  let more = true;
  while (more) {
    let b = v & 0x7f;
    v >>= 7;
    if ((v === 0 && (b & 0x40) === 0) || (v === -1 && (b & 0x40) !== 0)) more = false;
    else b |= 0x80;
    out.push(b);
  }
  return out;
}

function sleb64(vBig) {
  let v = BigInt.asIntN(64, vBig);
  const out = [];
  let more = true;
  while (more) {
    let b = Number(v & 0x7fn);
    v >>= 7n;
    if ((v === 0n && (b & 0x40) === 0) || (v === -1n && (b & 0x40) !== 0)) more = false;
    else b |= 0x80;
    out.push(b);
  }
  return out;
}

function strBytes(s) {
  const b = Buffer.from(s, 'utf8');
  return [...uleb(b.length), ...b];
}

function section(id, payload) {
  return [id, ...uleb(payload.length), ...payload];
}

// ============================================================================
// Memory Map (Compact L2-friendly layout; demand-paged subproblem tail)
// ============================================================================
export const MAX_LINES = 60000;
const CAP_LINES = 65536;
const HT_SLOTS = 65536; // 256 KiB open-addressing table: [epoch:8 | sig:8 | id:16]
const HT_MASK = HT_SLOTS - 1;
const MAX_DISTINCT = 56000;
const CAP_IDS = 57344;
const MAX_NODES = 131072; // Demand-paged at tail of scratch (<1 page touched on Kadane-Phi!)

let heapTop = 0;
function alloc(bytes, align = 16) {
  heapTop = (heapTop + align - 1) & ~(align - 1);
  const p = heapTop;
  heapTop += bytes;
  return p;
}

const DEC2_PTR = alloc(256, 16);
const STATE_PTR = alloc(128, 16);
const ST_NFULL = STATE_PTR + 0;
const ST_OLDBARE = STATE_PTR + 4;
const ST_MFULL = STATE_PTR + 8;
const ST_NEWBARE = STATE_PTR + 12;
const ST_EPOCH = STATE_PTR + 16;
const ST_SUB_EPOCH = STATE_PTR + 20;
const SCRATCH_DEC = STATE_PTR + 96;

// Core per-case tables (~1.72 MiB total; only active prefix faulted)
const OFF_A = alloc((CAP_LINES + 4) * 4, 16); // 256 KiB
const OFF_B = alloc((CAP_LINES + 4) * 4, 16); // 256 KiB
const IA = alloc(CAP_LINES * 2, 16);          // 128 KiB
const IB = alloc(CAP_LINES * 2, 16);          // 128 KiB
const HT_PTR = alloc(HT_SLOTS * 4, 16);       // 256 KiB
const ID_META = alloc(CAP_IDS * 8, 16);       // 448 KiB: [firstA:u16, cntA:u16, cntB:u16, posB:u16]
const SUB_STAMP = alloc(CAP_IDS * 4, 16);     // 224 KiB: (subEpoch << 16) | localId

// 6 x 128 KiB overlaid slots (strictly disjoint across Phases 2C -> 2D -> 3)
const S0 = alloc((CAP_LINES + 4) * 2, 16); // 2C.1: PREV_U | 2C.3: KR_A  | 2D+3: CHG_O
const S1 = alloc((CAP_LINES + 4) * 2, 16); // 2C.2: UX     | 2C.3+2D: CERT_X | 3: HUNK_S
const S2 = alloc((CAP_LINES + 4) * 2, 16); // 2C.2+3: MATCH_B (u8) | 2D+3: CHG_P
const S3 = alloc((CAP_LINES + 4) * 2, 16); // 2C.2+3: MATCH_A (u8) | 2D+3: CHG_D
const S4 = alloc((CAP_LINES + 4) * 2, 16); // 2C.3: KR_B   | 2D+3: CHG_I
const S5 = alloc((CAP_LINES + 4) * 2, 16); // 2C.3+2D: CERT_Y | 3: HUNK_E

const PREV_U = S0;
const UX = S1;
const MATCH_B = S2;
const MATCH_A = S3;
const KR_A = S0;
const KR_B = S4;
const CERT_X = S1;
const CERT_Y = S5;
const CHG_O = S0;
const CHG_P = S2;
const CHG_D = S3;
const CHG_I = S4;
const HUNK_S = S1;
const HUNK_E = S5;

// Subproblem solver buffers (under Kadane-Phi sn <= ~80, so only 1 x 4KB page each is ever faulted!)
const LOCAL_A = alloc(CAP_LINES * 2, 16);
const LOCAL_B = alloc(CAP_LINES * 2, 16);
const SUB_CNTA = alloc(CAP_LINES * 2, 16);
const SUB_CNTB = alloc(CAP_LINES * 2, 16);
const OCC_START = alloc((CAP_LINES + 4) * 2, 16);
const OCC_HI = alloc((CAP_LINES + 4) * 2, 16);
const OCC_B = alloc(CAP_LINES * 4, 16);
const TAILS_J = alloc((CAP_LINES + 4) * 4, 16);
const FRONT_HEAD = alloc((CAP_LINES + 4) * 4, 16);
const FRONT_TAIL = alloc((CAP_LINES + 4) * 4, 16);
const NODES_PTR = alloc(MAX_NODES * 12, 16);

export const IN_OFFSET = (heapTop + 65535) & ~65535;
const INITIAL_PAGES = (IN_OFFSET >>> 16) + 1;

const HDR_P1_OFF = DEC2_PTR + 200;
const HDR_P2_OFF = DEC2_PTR + 219;
const HDR_P3_OFF = DEC2_PTR + 224;
const HDR_P4_OFF = DEC2_PTR + 231;
const HDR_P5_OFF = DEC2_PTR + 240;

const OP = {
  unreachable: () => [0x00],
  block: (t = VOID, body) => [0x02, t, ...body.flat(Infinity), 0x0b],
  loop: (t = VOID, body) => [0x03, t, ...body.flat(Infinity), 0x0b],
  if_: (t = VOID, cond, thenB, elseB = null) =>
    elseB
      ? [...cond.flat(Infinity), 0x04, t, ...thenB.flat(Infinity), 0x05, ...elseB.flat(Infinity), 0x0b]
      : [...cond.flat(Infinity), 0x04, t, ...thenB.flat(Infinity), 0x0b],
  br: (d) => [0x0c, ...uleb(d)],
  br_if: (d, cond) => [...cond.flat(Infinity), 0x0d, ...uleb(d)],
  ret: (val = []) => [...val.flat(Infinity), 0x0f],
  call: (idx, ...args) => [...args.flat(Infinity), 0x10, ...uleb(idx)],
  drop: (v) => [...v.flat(Infinity), 0x1a],
  select: (a, b, c) => [...a.flat(Infinity), ...b.flat(Infinity), ...c.flat(Infinity), 0x1b],

  get: (l) => [0x20, ...uleb(l)],
  set: (l, v) => [...v.flat(Infinity), 0x21, ...uleb(l)],
  tee: (l, v) => [...v.flat(Infinity), 0x22, ...uleb(l)],

  i32: (c) => [0x41, ...sleb(c)],
  i64: (c) => [0x42, ...sleb64(c)],

  load32: (addr, off = 0, align = 2) => [...addr.flat(Infinity), 0x28, align, ...uleb(off)],
  load64u: (addr, off = 0, align = 0) => [...addr.flat(Infinity), 0x29, align, ...uleb(off)],
  load8u: (addr, off = 0) => [...addr.flat(Infinity), 0x2d, 0, ...uleb(off)],
  load16u: (addr, off = 0, align = 1) => [...addr.flat(Infinity), 0x2f, align, ...uleb(off)],
  store32: (addr, val, off = 0, align = 2) => [...addr.flat(Infinity), ...val.flat(Infinity), 0x36, align, ...uleb(off)],
  store64u: (addr, val, off = 0, align = 0) => [...addr.flat(Infinity), ...val.flat(Infinity), 0x37, align, ...uleb(off)],
  store8: (addr, val, off = 0) => [...addr.flat(Infinity), ...val.flat(Infinity), 0x3a, 0, ...uleb(off)],
  store16: (addr, val, off = 0, align = 1) => [...addr.flat(Infinity), ...val.flat(Infinity), 0x3b, align, ...uleb(off)],

  memSize: () => [0x3f, 0x00],
  memGrow: (pages) => [...pages.flat(Infinity), 0x40, 0x00],
  memCopy: (dst, src, len) => [...dst.flat(Infinity), ...src.flat(Infinity), ...len.flat(Infinity), 0xfc, ...uleb(10), 0x00, 0x00],
  memFill: (dst, val, len) => [...dst.flat(Infinity), ...val.flat(Infinity), ...len.flat(Infinity), 0xfc, ...uleb(11), 0x00],

  eqz: (a) => [...a.flat(Infinity), 0x45],
  eq: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x46],
  ne: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x47],
  lt_s: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x48],
  lt_u: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x49],
  gt_s: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x4a],
  gt_u: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x4b],
  le_s: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x4c],
  le_u: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x4d],
  ge_s: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x4e],
  ge_u: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x4f],

  ctz: (a) => [...a.flat(Infinity), 0x68],
  add: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x6a],
  sub: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x6b],
  mul: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x6c],
  and: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x71],
  or: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x72],
  xor: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x73],
  shl: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x74],
  shr_s: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x75],
  shr_u: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x76],

  ne64: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x52],
  mul64: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x7e],
  or64: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x84],
  xor64: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x85],
  shr64_u: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0x88],
  wrap64: (a) => [...a.flat(Infinity), 0xa7],
  ext32u: (a) => [...a.flat(Infinity), 0xad],

  // SIMD128
  v128Load: (addr, off = 0) => [...addr.flat(Infinity), 0xfd, ...uleb(0), 0, ...uleb(off)],
  v128Store: (addr, val, off = 0) => [...addr.flat(Infinity), ...val.flat(Infinity), 0xfd, ...uleb(11), 0, ...uleb(off)],
  i8x16Splat: (val) => [...val.flat(Infinity), 0xfd, ...uleb(15)],
  i8x16Eq: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0xfd, ...uleb(35)],
  v128Or: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0xfd, ...uleb(80)],
  v128Xor: (a, b) => [...a.flat(Infinity), ...b.flat(Infinity), 0xfd, ...uleb(81)],
  v128AnyTrue: (a) => [...a.flat(Infinity), 0xfd, ...uleb(83)],
  i8x16Bitmask: (a) => [...a.flat(Infinity), 0xfd, ...uleb(100)],
};

function makeFunc(params, localsList, buildFn) {
  const localTypes = [];
  let idx = params.length;
  const allocLocal = (t = I32) => {
    localTypes.push(t);
    return idx++;
  };
  const preLocals = localsList.map((t) => allocLocal(t));
  const code = buildFn(preLocals, allocLocal).flat(Infinity);
  for (let k = 0; k < code.length; k++) {
    if (typeof code[k] !== 'number' || !Number.isInteger(code[k]) || code[k] < 0 || code[k] > 255) {
      throw new Error(`Invalid byte at index ${k}: ${code[k]}`);
    }
  }
  const decls = [];
  for (const t of localTypes) {
    if (decls.length && decls[decls.length - 1][1] === t) decls[decls.length - 1][0]++;
    else decls.push([1, t]);
  }
  const encodedLocals = [...uleb(decls.length), ...decls.flatMap(([c, t]) => [...uleb(c), t])];
  const full = [...encodedLocals, ...code, 0x0b];
  return { params, results: [], body: [...uleb(full.length), ...full] };
}

const PRIME1 = -7046029254386353131n; // 0x9E3779B97F4A7C15
const PRIME2 = -4417276706812531889n; // 0xC2B2AE3D27D4EB4F

function inlineHash(p1, len1, h, h64) {
  return [
    OP.if_(VOID, OP.ge_u(OP.get(len1), OP.i32(8)), [
      OP.set(h64, OP.xor64(
        OP.load64u(OP.get(p1)),
        OP.mul64(OP.load64u(OP.add(OP.get(p1), OP.sub(OP.get(len1), OP.i32(8)))), OP.i64(PRIME1))
      )),
      OP.if_(VOID, OP.gt_u(OP.get(len1), OP.i32(16)), [
        OP.set(h64, OP.xor64(
          OP.get(h64),
          OP.mul64(OP.load64u(OP.add(OP.get(p1), OP.shr_u(OP.get(len1), OP.i32(1)))), OP.i64(PRIME2))
        )),
      ]),
      OP.set(h64, OP.mul64(OP.xor64(OP.get(h64), OP.ext32u(OP.get(len1))), OP.i64(PRIME1))),
    ], [
      OP.if_(VOID, OP.ge_u(OP.get(len1), OP.i32(4)), [
        OP.set(h64, OP.mul64(
          OP.xor64(
            OP.ext32u(OP.load32(OP.get(p1), 0, 0)),
            OP.mul64(OP.ext32u(OP.load32(OP.add(OP.get(p1), OP.sub(OP.get(len1), OP.i32(4))), 0, 0)), OP.i64(PRIME2))
          ),
          OP.i64(PRIME1)
        )),
      ], [
        OP.if_(VOID, OP.ge_u(OP.get(len1), OP.i32(2)), [
          OP.set(h64, OP.mul64(
            OP.ext32u(OP.or(
              OP.load16u(OP.get(p1), 0, 0),
              OP.shl(OP.load8u(OP.add(OP.get(p1), OP.sub(OP.get(len1), OP.i32(1)))), OP.i32(16))
            )),
            OP.i64(PRIME1)
          )),
        ], [
          OP.if_(VOID, OP.eq(OP.get(len1), OP.i32(1)), [
            OP.set(h64, OP.mul64(OP.ext32u(OP.load8u(OP.get(p1))), OP.i64(PRIME2))),
          ], [
            OP.set(h64, OP.i64(PRIME1)),
          ]),
        ]),
      ]),
    ]),
    OP.set(h, OP.wrap64(OP.xor64(OP.get(h64), OP.shr64_u(OP.get(h64), OP.i64(32n))))),
  ];
}

function inlineMemEq(p1, p2, len, eqRes, tmpA, tmpB, rem) {
  return [
    OP.set(eqRes, OP.i32(0)),
    OP.block(VOID, [
      OP.if_(VOID, OP.ge_u(OP.get(len), OP.i32(16)), [
        OP.set(rem, OP.sub(OP.get(len), OP.i32(16))),
        OP.br_if(1, OP.v128AnyTrue(OP.v128Xor(
          OP.v128Load(OP.add(OP.get(p1), OP.get(rem))),
          OP.v128Load(OP.add(OP.get(p2), OP.get(rem)))
        ))),
        OP.if_(VOID, OP.gt_u(OP.get(len), OP.i32(16)), [
          OP.br_if(2, OP.v128AnyTrue(OP.v128Xor(OP.v128Load(OP.get(p1)), OP.v128Load(OP.get(p2))))),
          OP.if_(VOID, OP.gt_u(OP.get(len), OP.i32(32)), [
            OP.set(tmpA, OP.add(OP.get(p1), OP.i32(16))),
            OP.set(tmpB, OP.add(OP.get(p2), OP.i32(16))),
            OP.set(rem, OP.sub(OP.get(len), OP.i32(16))),
            OP.block(VOID, [
              OP.loop(VOID, [
                OP.br_if(1, OP.le_u(OP.get(rem), OP.i32(16))),
                OP.br_if(5, OP.v128AnyTrue(OP.v128Xor(OP.v128Load(OP.get(tmpA)), OP.v128Load(OP.get(tmpB))))),
                OP.set(tmpA, OP.add(OP.get(tmpA), OP.i32(16))),
                OP.set(tmpB, OP.add(OP.get(tmpB), OP.i32(16))),
                OP.set(rem, OP.sub(OP.get(rem), OP.i32(16))),
                OP.br(0),
              ]),
            ]),
          ]),
        ]),
        OP.set(eqRes, OP.i32(1)),
        OP.br(1),
      ]),
      OP.if_(VOID, OP.ge_u(OP.get(len), OP.i32(8)), [
        OP.br_if(1, OP.ne64(OP.load64u(OP.get(p1)), OP.load64u(OP.get(p2)))),
        OP.set(rem, OP.sub(OP.get(len), OP.i32(8))),
        OP.br_if(1, OP.ne64(OP.load64u(OP.add(OP.get(p1), OP.get(rem))), OP.load64u(OP.add(OP.get(p2), OP.get(rem))))),
        OP.set(eqRes, OP.i32(1)),
        OP.br(1),
      ]),
      OP.if_(VOID, OP.ge_u(OP.get(len), OP.i32(4)), [
        OP.br_if(1, OP.ne(OP.load32(OP.get(p1), 0, 0), OP.load32(OP.get(p2), 0, 0))),
        OP.set(rem, OP.sub(OP.get(len), OP.i32(4))),
        OP.br_if(1, OP.ne(OP.load32(OP.add(OP.get(p1), OP.get(rem)), 0, 0), OP.load32(OP.add(OP.get(p2), OP.get(rem)), 0, 0))),
        OP.set(eqRes, OP.i32(1)),
        OP.br(1),
      ]),
      OP.if_(VOID, OP.ge_u(OP.get(len), OP.i32(2)), [
        OP.br_if(1, OP.ne(OP.load16u(OP.get(p1), 0, 0), OP.load16u(OP.get(p2), 0, 0))),
        OP.set(rem, OP.sub(OP.get(len), OP.i32(1))),
        OP.br_if(1, OP.ne(OP.load8u(OP.add(OP.get(p1), OP.get(rem))), OP.load8u(OP.add(OP.get(p2), OP.get(rem))))),
        OP.set(eqRes, OP.i32(1)),
        OP.br(1),
      ]),
      OP.if_(VOID, OP.eq(OP.get(len), OP.i32(1)), [
        OP.br_if(1, OP.ne(OP.load8u(OP.get(p1)), OP.load8u(OP.get(p2)))),
      ]),
      OP.set(eqRes, OP.i32(1)),
    ]),
  ];
}

// ============================================================================
// Functions
// 0: writeU32(outPtr, val) -> i32
// 1: ensureOutCap(neededEndByte) -> void
// 2: scanJsonLines(pos, end, offBase, metaPtr) -> i32
// 3: scanRawLines(ptr, len, offBase, metaPtr) -> i32
// 4: solveSub(px, nx, py, ny, pre, chgCount) -> i32
// 5: solveAndEmit(outPos, isJsonMode) -> i32
// 6: processCasesJson(inPtr, inLen, outPtr) -> i32
// 7: diffRawUtf8(oldPtr, oldLen, newPtr, newLen, outPtr) -> i32
// ============================================================================
const funcs = [];

// Func 0: writeU32(outPtr, val) -> i32
{
  const f = makeFunc([I32, I32], [I32, I32, I32], ([tmpPtr, q, r2]) => {
    const [outPtr, val] = [0, 1];
    const SCR = SCRATCH_DEC + 24;
    return [
      OP.if_(VOID, OP.lt_u(OP.get(val), OP.i32(10)), [
        OP.store8(OP.get(outPtr), OP.add(OP.get(val), OP.i32(48))),
        OP.ret(OP.add(OP.get(outPtr), OP.i32(1))),
      ]),
      OP.if_(VOID, OP.lt_u(OP.get(val), OP.i32(100)), [
        OP.store16(OP.get(outPtr), OP.load16u(OP.shl(OP.get(val), OP.i32(1)), DEC2_PTR, 1), 0, 0),
        OP.ret(OP.add(OP.get(outPtr), OP.i32(2))),
      ]),
      OP.set(tmpPtr, OP.i32(SCR)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.lt_u(OP.get(val), OP.i32(100))),
          OP.set(q, OP.wrap64(OP.shr64_u(OP.mul64(OP.ext32u(OP.get(val)), OP.i64(1374389535n)), OP.i64(37n)))),
          OP.set(r2, OP.sub(OP.get(val), OP.mul(OP.get(q), OP.i32(100)))),
          OP.set(val, OP.get(q)),
          OP.set(tmpPtr, OP.sub(OP.get(tmpPtr), OP.i32(2))),
          OP.store16(OP.get(tmpPtr), OP.load16u(OP.shl(OP.get(r2), OP.i32(1)), DEC2_PTR, 1), 0, 0),
          OP.br(0),
        ]),
      ]),
      OP.if_(VOID, OP.lt_u(OP.get(val), OP.i32(10)), [
        OP.set(tmpPtr, OP.sub(OP.get(tmpPtr), OP.i32(1))),
        OP.store8(OP.get(tmpPtr), OP.add(OP.get(val), OP.i32(48))),
      ], [
        OP.set(tmpPtr, OP.sub(OP.get(tmpPtr), OP.i32(2))),
        OP.store16(OP.get(tmpPtr), OP.load16u(OP.shl(OP.get(val), OP.i32(1)), DEC2_PTR, 1), 0, 0),
      ]),
      OP.set(q, OP.sub(OP.i32(SCR), OP.get(tmpPtr))),
      OP.store64u(OP.get(outPtr), OP.load64u(OP.get(tmpPtr))),
      OP.if_(VOID, OP.gt_u(OP.get(q), OP.i32(8)), [
        OP.store32(OP.add(OP.get(outPtr), OP.i32(8)), OP.load32(OP.add(OP.get(tmpPtr), OP.i32(8)), 0, 0), 0, 0),
      ]),
      OP.ret(OP.add(OP.get(outPtr), OP.get(q))),
    ];
  });
  f.results = [I32];
  funcs.push(f);
}

// Func 1: ensureOutCap(neededEndByte) -> void
{
  const f = makeFunc([I32], [I32, I32], ([curBytes, addPages]) => {
    const [needed] = [0];
    return [
      OP.set(curBytes, OP.shl(OP.memSize(), OP.i32(16))),
      OP.if_(VOID, OP.gt_u(OP.get(needed), OP.get(curBytes)), [
        OP.set(addPages, OP.add(OP.shr_u(OP.sub(OP.get(needed), OP.get(curBytes)), OP.i32(16)), OP.i32(8))),
        OP.drop(OP.memGrow(OP.get(addPages))),
      ]),
    ];
  });
  f.results = [];
  funcs.push(f);
}

// Func 2: scanJsonLines(pos, end, offBase, metaPtr) -> i32
// 32B (2x16B) Combined-Bitmask Draining SIMD128 Scanner with 4-byte \r\n fast skip!
{
  const f = makeFunc(
    [I32, I32, I32, I32],
    [I32, I32, I32, I32, I32, I32, V128, V128, V128, V128],
    ([nLines, lineStart, mask, k, hitPos, w, vBs, vQt, c0, c1]) => {
      const [pos, end, offBase, metaPtr] = [0, 1, 2, 3];
      return [
        OP.set(vBs, OP.i8x16Splat(OP.i32(0x5c))),
        OP.set(vQt, OP.i8x16Splat(OP.i32(0x22))),
        OP.set(nLines, OP.i32(0)),
        OP.set(lineStart, OP.get(pos)),
        OP.store32(OP.get(offBase), OP.get(pos)),

        OP.block(VOID, [ // $outerExit
          OP.loop(VOID, [ // $chunkLoop
            OP.br_if(1, OP.ge_u(OP.get(pos), OP.get(end))),
            OP.block(VOID, [ // $hasHit
              OP.loop(VOID, [
                OP.set(c0, OP.v128Load(OP.get(pos), 0)),
                OP.set(c1, OP.v128Load(OP.get(pos), 16)),
                OP.set(mask, OP.or(
                  OP.i8x16Bitmask(OP.v128Or(OP.i8x16Eq(OP.get(c0), OP.get(vBs)), OP.i8x16Eq(OP.get(c0), OP.get(vQt)))),
                  OP.shl(OP.i8x16Bitmask(OP.v128Or(OP.i8x16Eq(OP.get(c1), OP.get(vBs)), OP.i8x16Eq(OP.get(c1), OP.get(vQt)))), OP.i32(16))
                )),
                OP.br_if(1, OP.ne(OP.get(mask), OP.i32(0))),
                OP.set(pos, OP.add(OP.get(pos), OP.i32(32))),
                OP.br_if(2, OP.ge_u(OP.get(pos), OP.get(end))),
                OP.br(0),
              ]),
            ]),

            // Drain all set bits in 32-bit `mask` covering [pos .. pos + 32)
            OP.block(VOID, [ // $customPosJump
              OP.block(VOID, [ // $doneMask
                OP.loop(VOID, [ // $drainLoop
                  OP.set(k, OP.ctz(OP.get(mask))),
                  OP.set(hitPos, OP.add(OP.get(pos), OP.get(k))),
                  OP.if_(VOID, OP.ge_u(OP.get(hitPos), OP.get(end)), [OP.ret(OP.i32(-1))]),
                  OP.set(w, OP.load16u(OP.get(hitPos), 0, 0)),

                  // Closing quote '"' (0x22)
                  OP.if_(VOID, OP.eq(OP.and(OP.get(w), OP.i32(0xff)), OP.i32(0x22)), [
                    OP.if_(VOID, OP.gt_u(OP.get(hitPos), OP.get(lineStart)), [
                      OP.set(nLines, OP.add(OP.get(nLines), OP.i32(1))),
                      OP.if_(VOID, OP.gt_u(OP.get(nLines), OP.i32(MAX_LINES)), [OP.ret(OP.i32(-2))]),
                      OP.store32(OP.add(OP.get(offBase), OP.shl(OP.get(nLines), OP.i32(2))), OP.get(hitPos)),
                      OP.store32(OP.get(metaPtr), OP.get(nLines), 0),
                      OP.store32(OP.get(metaPtr), OP.i32(1), 4),
                    ], [
                      OP.store32(OP.get(metaPtr), OP.get(nLines), 0),
                      OP.store32(OP.get(metaPtr), OP.i32(0), 4),
                    ]),
                    OP.ret(OP.add(OP.get(hitPos), OP.i32(1))),
                  ]),

                  OP.if_(VOID, OP.ge_u(OP.add(OP.get(hitPos), OP.i32(1)), OP.get(end)), [OP.ret(OP.i32(-1))]),
                  OP.set(w, OP.shr_u(OP.get(w), OP.i32(8))),

                  // Fast path 1: '\n' (0x6e)
                  OP.if_(VOID, OP.eq(OP.get(w), OP.i32(0x6e)), [
                    OP.set(lineStart, OP.add(OP.get(hitPos), OP.i32(2))),
                    OP.set(nLines, OP.add(OP.get(nLines), OP.i32(1))),
                    OP.if_(VOID, OP.gt_u(OP.get(nLines), OP.i32(MAX_LINES)), [OP.ret(OP.i32(-2))]),
                    OP.store32(OP.add(OP.get(offBase), OP.shl(OP.get(nLines), OP.i32(2))), OP.get(lineStart)),
                    OP.set(mask, OP.and(OP.get(mask), OP.sub(OP.get(mask), OP.i32(1)))),
                    OP.br_if(1, OP.ne(OP.get(mask), OP.i32(0))),
                    OP.br(2),
                  ]),

                  // Fast path 2: '\r\n' (0x5c 0x72 0x5c 0x6e) in a single step!
                  OP.if_(VOID, OP.eq(OP.get(w), OP.i32(0x72)), [
                    OP.if_(VOID, OP.eq(OP.load16u(OP.get(hitPos), 2, 0), OP.i32(0x6e5c)), [
                      OP.set(lineStart, OP.add(OP.get(hitPos), OP.i32(4))),
                      OP.set(nLines, OP.add(OP.get(nLines), OP.i32(1))),
                      OP.if_(VOID, OP.gt_u(OP.get(nLines), OP.i32(MAX_LINES)), [OP.ret(OP.i32(-2))]),
                      OP.store32(OP.add(OP.get(offBase), OP.shl(OP.get(nLines), OP.i32(2))), OP.get(lineStart)),
                      OP.if_(VOID, OP.ge_u(OP.get(k), OP.i32(29)), [
                        OP.set(pos, OP.get(lineStart)),
                        OP.br(5),
                      ]),
                      OP.set(mask, OP.and(OP.get(mask), OP.xor(OP.shl(OP.i32(15), OP.get(k)), OP.i32(-1)))),
                      OP.br_if(2, OP.ne(OP.get(mask), OP.i32(0))),
                      OP.br(3),
                    ]),
                  ]),

                  // '\u' or '\/' -> fallback to exact UTF-16 JS
                  OP.if_(VOID, OP.or(OP.eq(OP.get(w), OP.i32(0x75)), OP.eq(OP.get(w), OP.i32(0x2f))), [
                    OP.ret(OP.i32(-1)),
                  ]),

                  // Other 2-byte escape (\r alone, \t, \\, \", \b, \f)
                  OP.if_(VOID, OP.eq(OP.get(k), OP.i32(31)), [
                    OP.set(pos, OP.add(OP.get(pos), OP.i32(33))),
                    OP.br(3),
                  ]),
                  OP.set(mask, OP.and(OP.get(mask), OP.xor(OP.shl(OP.i32(3), OP.get(k)), OP.i32(-1)))),
                  OP.br_if(0, OP.ne(OP.get(mask), OP.i32(0))),
                ]),
              ]),
              OP.set(pos, OP.add(OP.get(pos), OP.i32(32))),
            ]),
            OP.br(0),
          ]),
        ]),
        OP.ret(OP.i32(-1)),
      ];
    }
  );
  f.results = [I32];
  funcs.push(f);
}

// Func 3: scanRawLines(ptr, len, offBase, metaPtr) -> i32
{
  const f = makeFunc([I32, I32, I32, I32], [I32, I32, I32, I32, I32, V128], ([pos, end, nLines, lineStart, mask, vNl]) => {
    const [ptr, len, offBase, metaPtr] = [0, 1, 2, 3];
    return [
      OP.set(pos, OP.get(ptr)),
      OP.set(end, OP.add(OP.get(ptr), OP.get(len))),
      OP.set(nLines, OP.i32(0)),
      OP.set(lineStart, OP.get(pos)),
      OP.store32(OP.get(offBase), OP.get(pos)),
      OP.set(vNl, OP.i8x16Splat(OP.i32(0x0a))),

      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.gt_u(OP.add(OP.get(pos), OP.i32(16)), OP.get(end))),
          OP.set(mask, OP.i8x16Bitmask(OP.i8x16Eq(OP.v128Load(OP.get(pos)), OP.get(vNl)))),
          OP.if_(VOID, OP.ne(OP.get(mask), OP.i32(0)), [
            OP.block(VOID, [
              OP.loop(VOID, [
                OP.br_if(1, OP.eqz(OP.get(mask))),
                OP.set(lineStart, OP.add(OP.add(OP.get(pos), OP.ctz(OP.get(mask))), OP.i32(1))),
                OP.set(nLines, OP.add(OP.get(nLines), OP.i32(1))),
                OP.if_(VOID, OP.gt_u(OP.get(nLines), OP.i32(MAX_LINES)), [OP.ret(OP.i32(-2))]),
                OP.store32(OP.add(OP.get(offBase), OP.shl(OP.get(nLines), OP.i32(2))), OP.get(lineStart)),
                OP.set(mask, OP.and(OP.get(mask), OP.sub(OP.get(mask), OP.i32(1)))),
                OP.br(0),
              ]),
            ]),
          ]),
          OP.set(pos, OP.add(OP.get(pos), OP.i32(16))),
          OP.br(0),
        ]),
      ]),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.ge_u(OP.get(pos), OP.get(end))),
          OP.if_(VOID, OP.eq(OP.load8u(OP.get(pos)), OP.i32(0x0a)), [
            OP.set(lineStart, OP.add(OP.get(pos), OP.i32(1))),
            OP.set(nLines, OP.add(OP.get(nLines), OP.i32(1))),
            OP.if_(VOID, OP.gt_u(OP.get(nLines), OP.i32(MAX_LINES)), [OP.ret(OP.i32(-2))]),
            OP.store32(OP.add(OP.get(offBase), OP.shl(OP.get(nLines), OP.i32(2))), OP.get(lineStart)),
          ]),
          OP.set(pos, OP.add(OP.get(pos), OP.i32(1))),
          OP.br(0),
        ]),
      ]),
      OP.if_(VOID, OP.gt_u(OP.get(end), OP.get(lineStart)), [
        OP.set(nLines, OP.add(OP.get(nLines), OP.i32(1))),
        OP.if_(VOID, OP.gt_u(OP.get(nLines), OP.i32(MAX_LINES)), [OP.ret(OP.i32(-2))]),
        OP.store32(OP.add(OP.get(offBase), OP.shl(OP.get(nLines), OP.i32(2))), OP.get(end)),
        OP.store32(OP.get(metaPtr), OP.get(nLines), 0),
        OP.store32(OP.get(metaPtr), OP.i32(1), 4),
      ], [
        OP.store32(OP.get(metaPtr), OP.get(nLines), 0),
        OP.store32(OP.get(metaPtr), OP.i32(0), 4),
      ]),
      OP.ret(OP.i32(0)),
    ];
  });
  f.results = [I32];
  funcs.push(f);
}

// Func 4: solveSub(px, nx, py, ny, pre, chgCount) -> i32
{
  const f = makeFunc([I32, I32, I32, I32, I32, I32], new Array(32).fill(I32), (L) => {
    const [px, nx, py, ny, pre, chgCount] = [0, 1, 2, 3, 4, 5];
    let li = 0;
    const sn = L[li++], sm = L[li++], subEp = L[li++], nIds = L[li++];
    const i = L[li++], j = L[li++], id = L[li++], lid = L[li++];
    const stamp = L[li++], bMatch = L[li++], MA = L[li++], MB = L[li++];
    const matched = L[li++], C = L[li++], S = L[li++], Lcur = L[li++];
    const nodeCount = L[li++], mx = L[li++], my = L[li++], lMin = L[li++];
    const lo = L[li++], hi = L[li++], mid = L[li++], pIdx = L[li++];
    const cur = L[li++], slotPtr = L[li++], candIdx = L[li++], p1 = L[li++];
    const p2 = L[li++], tmpA = L[li++], tmpB = L[li++], rem = L[li++];

    const ia_get = (idx) => OP.load16u(OP.add(OP.i32(IA), OP.shl(idx, OP.i32(1))));
    const ib_get = (idx) => OP.load16u(OP.add(OP.i32(IB), OP.shl(idx, OP.i32(1))));
    const locA_get = (idx) => OP.load16u(OP.add(OP.i32(LOCAL_A), OP.shl(idx, OP.i32(1))));
    const locA_set = (idx, v) => OP.store16(OP.add(OP.i32(LOCAL_A), OP.shl(idx, OP.i32(1))), v);
    const locB_get = (idx) => OP.load16u(OP.add(OP.i32(LOCAL_B), OP.shl(idx, OP.i32(1))));
    const locB_set = (idx, v) => OP.store16(OP.add(OP.i32(LOCAL_B), OP.shl(idx, OP.i32(1))), v);
    const sCntA_get = (idx) => OP.load16u(OP.add(OP.i32(SUB_CNTA), OP.shl(idx, OP.i32(1))));
    const sCntA_set = (idx, v) => OP.store16(OP.add(OP.i32(SUB_CNTA), OP.shl(idx, OP.i32(1))), v);
    const sCntB_get = (idx) => OP.load16u(OP.add(OP.i32(SUB_CNTB), OP.shl(idx, OP.i32(1))));
    const sCntB_set = (idx, v) => OP.store16(OP.add(OP.i32(SUB_CNTB), OP.shl(idx, OP.i32(1))), v);
    const stampAddr = (idx) => OP.add(OP.i32(SUB_STAMP), OP.shl(idx, OP.i32(2)));

    const occStart_get = (idx) => OP.load16u(OP.add(OP.i32(OCC_START), OP.shl(idx, OP.i32(1))));
    const occStart_set = (idx, v) => OP.store16(OP.add(OP.i32(OCC_START), OP.shl(idx, OP.i32(1))), v);
    const occHi_get = (idx) => OP.load16u(OP.add(OP.i32(OCC_HI), OP.shl(idx, OP.i32(1))));
    const occHi_set = (idx, v) => OP.store16(OP.add(OP.i32(OCC_HI), OP.shl(idx, OP.i32(1))), v);
    const occB_get = (idx) => OP.load32(OP.add(OP.i32(OCC_B), OP.shl(idx, OP.i32(2))));
    const occB_set = (idx, v) => OP.store32(OP.add(OP.i32(OCC_B), OP.shl(idx, OP.i32(2))), v);

    const tailsJ_get = (idx) => OP.load32(OP.add(OP.i32(TAILS_J), OP.shl(idx, OP.i32(2))));
    const tailsJ_set = (idx, v) => OP.store32(OP.add(OP.i32(TAILS_J), OP.shl(idx, OP.i32(2))), v);
    const fHead_get = (idx) => OP.load32(OP.add(OP.i32(FRONT_HEAD), OP.shl(idx, OP.i32(2))));
    const fHead_set = (idx, v) => OP.store32(OP.add(OP.i32(FRONT_HEAD), OP.shl(idx, OP.i32(2))), v);
    const fTail_get = (idx) => OP.load32(OP.add(OP.i32(FRONT_TAIL), OP.shl(idx, OP.i32(2))));
    const fTail_set = (idx, v) => OP.store32(OP.add(OP.i32(FRONT_TAIL), OP.shl(idx, OP.i32(2))), v);
    const nodeAddr = (idx) => OP.add(OP.i32(NODES_PTR), OP.mul(idx, OP.i32(12)));

    const chgO_set = (idx, v) => OP.store16(OP.add(OP.i32(CHG_O), OP.shl(idx, OP.i32(1))), v);
    const chgP_set = (idx, v) => OP.store16(OP.add(OP.i32(CHG_P), OP.shl(idx, OP.i32(1))), v);
    const chgD_set = (idx, v) => OP.store16(OP.add(OP.i32(CHG_D), OP.shl(idx, OP.i32(1))), v);
    const chgI_set = (idx, v) => OP.store16(OP.add(OP.i32(CHG_I), OP.shl(idx, OP.i32(1))), v);

    return [
      OP.set(sn, OP.sub(OP.get(nx), OP.get(px))),
      OP.set(sm, OP.sub(OP.get(ny), OP.get(py))),

      OP.set(subEp, OP.add(OP.load32(OP.i32(ST_SUB_EPOCH)), OP.i32(1))),
      OP.if_(VOID, OP.ge_u(OP.get(subEp), OP.i32(65536)), [
        OP.memFill(OP.i32(SUB_STAMP), OP.i32(0), OP.i32(CAP_IDS * 4)),
        OP.set(subEp, OP.i32(1)),
      ]),
      OP.store32(OP.i32(ST_SUB_EPOCH), OP.get(subEp)),

      OP.set(nIds, OP.i32(0)),
      OP.set(i, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.ge_u(OP.get(i), OP.get(sn))),
          OP.set(id, ia_get(OP.add(OP.get(px), OP.get(i)))),
          OP.set(slotPtr, stampAddr(OP.get(id))),
          OP.set(stamp, OP.load32(OP.get(slotPtr))),
          OP.if_(VOID, OP.ne(OP.shr_u(OP.get(stamp), OP.i32(16)), OP.get(subEp)), [
            OP.set(lid, OP.get(nIds)),
            OP.set(nIds, OP.add(OP.get(lid), OP.i32(1))),
            OP.store32(OP.get(slotPtr), OP.or(OP.shl(OP.get(subEp), OP.i32(16)), OP.get(lid))),
            sCntA_set(OP.get(lid), OP.i32(1)),
            sCntB_set(OP.get(lid), OP.i32(0)),
          ], [
            OP.set(lid, OP.and(OP.get(stamp), OP.i32(0xffff))),
            sCntA_set(OP.get(lid), OP.add(sCntA_get(OP.get(lid)), OP.i32(1))),
          ]),
          locA_set(OP.get(i), OP.get(lid)),
          OP.set(i, OP.add(OP.get(i), OP.i32(1))),
          OP.br(0),
        ]),
      ]),

      OP.set(bMatch, OP.i32(0)),
      OP.set(j, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.ge_u(OP.get(j), OP.get(sm))),
          OP.set(id, ib_get(OP.add(OP.get(py), OP.get(j)))),
          OP.set(lid, OP.i32(0xffff)),
          OP.if_(VOID, OP.ne(OP.get(id), OP.i32(0xffff)), [
            OP.set(stamp, OP.load32(stampAddr(OP.get(id)))),
            OP.if_(VOID, OP.eq(OP.shr_u(OP.get(stamp), OP.i32(16)), OP.get(subEp)), [
              OP.set(lid, OP.and(OP.get(stamp), OP.i32(0xffff))),
              sCntB_set(OP.get(lid), OP.add(sCntB_get(OP.get(lid)), OP.i32(1))),
              OP.set(bMatch, OP.add(OP.get(bMatch), OP.i32(1))),
            ]),
          ]),
          locB_set(OP.get(j), OP.get(lid)),
          OP.set(j, OP.add(OP.get(j), OP.i32(1))),
          OP.br(0),
        ]),
      ]),

      OP.if_(VOID, OP.eqz(OP.get(bMatch)), [
        chgO_set(OP.get(chgCount), OP.add(OP.get(pre), OP.get(px))),
        chgP_set(OP.get(chgCount), OP.add(OP.get(pre), OP.get(py))),
        chgD_set(OP.get(chgCount), OP.get(sn)),
        chgI_set(OP.get(chgCount), OP.get(sm)),
        OP.ret(OP.add(OP.get(chgCount), OP.i32(1))),
      ]),

      occStart_set(OP.i32(0), OP.i32(0)),
      OP.set(MA, OP.i32(0)),
      OP.set(i, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.ge_u(OP.get(i), OP.get(nIds))),
          OP.set(p1, occStart_get(OP.get(i))),
          occHi_set(OP.get(i), OP.get(p1)),
          OP.set(p2, sCntB_get(OP.get(i))),
          OP.if_(VOID, OP.gt_u(OP.get(p2), OP.i32(0)), [
            OP.set(MA, OP.add(OP.get(MA), sCntA_get(OP.get(i)))),
          ]),
          occStart_set(OP.add(OP.get(i), OP.i32(1)), OP.add(OP.get(p1), OP.get(p2))),
          OP.set(i, OP.add(OP.get(i), OP.i32(1))),
          OP.br(0),
        ]),
      ]),
      OP.set(my, OP.i32(0)),
      OP.set(j, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.ge_u(OP.get(j), OP.get(sm))),
          OP.set(lid, locB_get(OP.get(j))),
          OP.if_(VOID, OP.ne(OP.get(lid), OP.i32(0xffff)), [
            OP.set(p1, occHi_get(OP.get(lid))),
            occB_set(OP.get(p1), OP.or(OP.shl(OP.get(j), OP.i32(16)), OP.get(my))),
            occHi_set(OP.get(lid), OP.add(OP.get(p1), OP.i32(1))),
            OP.set(my, OP.add(OP.get(my), OP.i32(1))),
          ]),
          OP.set(j, OP.add(OP.get(j), OP.i32(1))),
          OP.br(0),
        ]),
      ]),
      OP.set(MB, OP.get(bMatch)),
      OP.memCopy(OP.i32(OCC_HI), OP.i32(OCC_START), OP.shl(OP.get(nIds), OP.i32(1))),

      OP.set(p1, OP.i32(0)), OP.set(p2, OP.i32(0)), OP.set(matched, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.or(OP.ge_u(OP.get(p1), OP.get(sn)), OP.ge_u(OP.get(p2), OP.get(sm)))),
          OP.if_(VOID, OP.eq(locA_get(OP.get(p1)), locB_get(OP.get(p2))), [
            OP.set(matched, OP.add(OP.get(matched), OP.i32(1))),
            OP.set(p1, OP.add(OP.get(p1), OP.i32(1))),
            OP.set(p2, OP.add(OP.get(p2), OP.i32(1))),
          ], [
            OP.if_(VOID, OP.gt_s(OP.sub(OP.get(sn), OP.get(p1)), OP.sub(OP.get(sm), OP.get(p2))),
              [OP.set(p1, OP.add(OP.get(p1), OP.i32(1)))],
              [OP.set(p2, OP.add(OP.get(p2), OP.i32(1)))]
            ),
          ]),
          OP.br(0),
        ]),
      ]),

      OP.if_(VOID, OP.and(OP.ge_u(OP.get(sn), OP.i32(64)), OP.ge_u(OP.get(sm), OP.i32(64))), [
        OP.set(Lcur, OP.i32(0)),
        tailsJ_set(OP.i32(0), OP.i32(-1)),
        OP.set(i, OP.i32(0)),
        OP.block(VOID, [
          OP.loop(VOID, [
            OP.br_if(1, OP.ge_u(OP.get(i), OP.get(sn))),
            OP.set(lid, locA_get(OP.get(i))),
            OP.if_(VOID, OP.and(OP.eq(sCntA_get(OP.get(lid)), OP.i32(1)), OP.eq(sCntB_get(OP.get(lid)), OP.i32(1))), [
              OP.set(j, OP.shr_u(occB_get(occStart_get(OP.get(lid))), OP.i32(16))),
              OP.if_(VOID, OP.gt_s(OP.get(j), tailsJ_get(OP.get(Lcur))), [
                OP.set(Lcur, OP.add(OP.get(Lcur), OP.i32(1))),
                tailsJ_set(OP.get(Lcur), OP.get(j)),
              ], [
                OP.set(lo, OP.i32(1)),
                OP.set(hi, OP.get(Lcur)),
                OP.block(VOID, [
                  OP.loop(VOID, [
                    OP.br_if(1, OP.ge_s(OP.get(lo), OP.get(hi))),
                    OP.set(mid, OP.shr_u(OP.add(OP.get(lo), OP.get(hi)), OP.i32(1))),
                    OP.if_(VOID, OP.ge_s(tailsJ_get(OP.get(mid)), OP.get(j)),
                      [OP.set(hi, OP.get(mid))],
                      [OP.set(lo, OP.add(OP.get(mid), OP.i32(1)))]
                    ),
                    OP.br(0),
                  ]),
                ]),
                tailsJ_set(OP.get(lo), OP.get(j)),
              ]),
            ]),
            OP.set(i, OP.add(OP.get(i), OP.i32(1))),
            OP.br(0),
          ]),
        ]),
        OP.if_(VOID, OP.gt_u(OP.get(Lcur), OP.get(matched)), [OP.set(matched, OP.get(Lcur))]),
      ]),

      OP.set(C, OP.sub(OP.get(MA), OP.get(matched))),
      OP.set(S, OP.sub(OP.get(MB), OP.get(matched))),

      OP.set(p1, OP.select(OP.get(MA), OP.get(MB), OP.lt_u(OP.get(MA), OP.get(MB)))),
      tailsJ_set(OP.i32(0), OP.i32(-1)),
      OP.set(i, OP.i32(1)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.gt_u(OP.get(i), OP.add(OP.get(p1), OP.i32(1)))),
          tailsJ_set(OP.get(i), OP.add(OP.get(sm), OP.i32(1))),
          fHead_set(OP.get(i), OP.i32(-1)),
          OP.set(i, OP.add(OP.get(i), OP.i32(1))),
          OP.br(0),
        ]),
      ]),
      OP.store32(OP.i32(NODES_PTR), OP.i32(0), 0),
      OP.store32(OP.i32(NODES_PTR), OP.i32(-1), 4),
      OP.store32(OP.i32(NODES_PTR), OP.i32(-1), 8),
      fHead_set(OP.i32(0), OP.i32(0)),
      fTail_set(OP.i32(0), OP.i32(0)),
      OP.set(nodeCount, OP.i32(1)),
      OP.set(Lcur, OP.i32(0)),

      OP.set(mx, OP.i32(0)),
      OP.set(i, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.ge_u(OP.get(i), OP.get(sn))),
          OP.set(lid, locA_get(OP.get(i))),
          OP.set(stamp, sCntB_get(OP.get(lid))),
          OP.if_(VOID, OP.ne(OP.get(stamp), OP.i32(0)), [
            OP.if_(VOID, OP.eq(OP.get(stamp), OP.i32(1)), [
              OP.block(VOID, [
                OP.set(stamp, occB_get(occStart_get(OP.get(lid)))),
                OP.set(j, OP.shr_u(OP.get(stamp), OP.i32(16))),
                OP.set(my, OP.and(OP.get(stamp), OP.i32(0xffff))),
                OP.br_if(0, OP.or(
                  OP.lt_s(OP.get(my), OP.sub(OP.get(mx), OP.get(C))),
                  OP.gt_s(OP.get(my), OP.add(OP.get(mx), OP.get(S)))
                )),
                OP.set(lMin, OP.add(OP.i32(1), OP.sub(OP.get(mx), OP.get(C)))),
                OP.set(tmpA, OP.add(OP.i32(1), OP.sub(OP.get(my), OP.get(S)))),
                OP.if_(VOID, OP.gt_s(OP.get(tmpA), OP.get(lMin)), [OP.set(lMin, OP.get(tmpA))]),
                OP.if_(VOID, OP.lt_s(OP.get(lMin), OP.i32(1)), [OP.set(lMin, OP.i32(1))]),
                OP.br_if(0, OP.or(
                  OP.gt_s(OP.get(lMin), OP.add(OP.get(Lcur), OP.i32(1))),
                  OP.ge_s(tailsJ_get(OP.sub(OP.get(lMin), OP.i32(1))), OP.get(j))
                )),

                OP.if_(VOID, OP.gt_s(OP.get(j), tailsJ_get(OP.get(Lcur))), [
                  OP.set(Lcur, OP.add(OP.get(Lcur), OP.i32(1))),
                  OP.set(lo, OP.get(Lcur)),
                  tailsJ_set(OP.get(lo), OP.get(j)),
                ], [
                  OP.set(hi, OP.add(OP.i32(1), OP.select(OP.get(mx), OP.get(my), OP.lt_s(OP.get(mx), OP.get(my))))),
                  OP.if_(VOID, OP.gt_s(OP.get(hi), OP.get(Lcur)), [OP.set(hi, OP.get(Lcur))]),
                  OP.set(lo, OP.get(lMin)),
                  OP.br_if(1, OP.gt_s(OP.get(lo), OP.get(hi))),
                  OP.set(rem, OP.sub(tailsJ_get(OP.get(hi)), OP.get(j))),
                  OP.br_if(1, OP.eqz(OP.get(rem))),
                  OP.if_(VOID, OP.gt_s(OP.get(rem), OP.i32(0)), [
                    OP.set(tmpA, OP.sub(OP.get(hi), OP.get(rem))),
                    OP.if_(VOID, OP.ge_s(OP.get(tmpA), OP.get(lo)), [
                      OP.set(tmpB, tailsJ_get(OP.get(tmpA))),
                      OP.br_if(3, OP.eq(OP.get(tmpB), OP.get(j))),
                      OP.set(lo, OP.add(OP.get(tmpA), OP.i32(1))),
                    ]),
                  ]),
                  OP.if_(VOID, OP.lt_s(OP.get(lo), OP.get(hi)), [
                    OP.set(tmpA, OP.add(OP.sub(OP.get(lo), OP.i32(1)), OP.sub(OP.get(j), tailsJ_get(OP.sub(OP.get(lo), OP.i32(1)))))),
                    OP.if_(VOID, OP.lt_s(OP.get(tmpA), OP.get(hi)), [OP.set(hi, OP.get(tmpA))]),
                    OP.block(VOID, [
                      OP.loop(VOID, [
                        OP.br_if(1, OP.ge_s(OP.get(lo), OP.get(hi))),
                        OP.set(mid, OP.shr_u(OP.add(OP.get(lo), OP.get(hi)), OP.i32(1))),
                        OP.if_(VOID, OP.ge_s(tailsJ_get(OP.get(mid)), OP.get(j)),
                          [OP.set(hi, OP.get(mid))],
                          [OP.set(lo, OP.add(OP.get(mid), OP.i32(1)))]
                        ),
                        OP.br(0),
                      ]),
                    ]),
                  ]),
                  OP.br_if(1, OP.eq(tailsJ_get(OP.get(lo)), OP.get(j))),
                  tailsJ_set(OP.get(lo), OP.get(j)),
                ]),

                OP.set(pIdx, fHead_get(OP.sub(OP.get(lo), OP.i32(1)))),
                OP.block(VOID, [
                  OP.loop(VOID, [
                    OP.br_if(1, OP.le_u(OP.shr_u(OP.load32(nodeAddr(OP.get(pIdx)), 0), OP.i32(16)), OP.get(j))),
                    OP.set(pIdx, OP.load32(nodeAddr(OP.get(pIdx)), 8)),
                    OP.br(0),
                  ]),
                ]),

                OP.if_(VOID, OP.ge_u(OP.get(nodeCount), OP.i32(MAX_NODES)), [OP.ret(OP.i32(-2))]),
                OP.set(cur, OP.get(nodeCount)),
                OP.set(nodeCount, OP.add(OP.get(cur), OP.i32(1))),
                OP.set(slotPtr, nodeAddr(OP.get(cur))),
                OP.store32(OP.get(slotPtr), OP.or(OP.shl(OP.add(OP.get(j), OP.i32(1)), OP.i32(16)), OP.get(i)), 0),
                OP.store32(OP.get(slotPtr), OP.get(pIdx), 4),
                OP.store32(OP.get(slotPtr), OP.i32(-1), 8),
                OP.if_(VOID, OP.eq(fHead_get(OP.get(lo)), OP.i32(-1)), [
                  fHead_set(OP.get(lo), OP.get(cur)),
                  fTail_set(OP.get(lo), OP.get(cur)),
                ], [
                  OP.store32(nodeAddr(fTail_get(OP.get(lo))), OP.get(cur), 8),
                  fTail_set(OP.get(lo), OP.get(cur)),
                ]),

                OP.if_(VOID, OP.and(OP.eq(OP.get(lo), OP.get(Lcur)), OP.eq(fHead_get(OP.get(Lcur)), OP.get(cur))), [
                  OP.block(VOID, [
                    OP.loop(VOID, [
                      OP.br_if(1, OP.or(
                        OP.ge_u(OP.add(OP.get(i), OP.i32(1)), OP.get(sn)),
                        OP.ge_u(OP.add(OP.get(j), OP.i32(1)), OP.get(sm))
                      )),
                      OP.set(lid, locA_get(OP.add(OP.get(i), OP.i32(1)))),
                      OP.br_if(1, OP.ne(OP.get(lid), locB_get(OP.add(OP.get(j), OP.i32(1))))),
                      OP.br_if(1, OP.ne(sCntB_get(OP.get(lid)), OP.i32(1))),
                      OP.if_(VOID, OP.ge_u(OP.get(nodeCount), OP.i32(MAX_NODES)), [OP.ret(OP.i32(-2))]),
                      OP.set(i, OP.add(OP.get(i), OP.i32(1))),
                      OP.set(mx, OP.add(OP.get(mx), OP.i32(1))),
                      OP.set(j, OP.add(OP.get(j), OP.i32(1))),
                      OP.set(Lcur, OP.add(OP.get(Lcur), OP.i32(1))),
                      tailsJ_set(OP.get(Lcur), OP.get(j)),
                      OP.set(pIdx, OP.get(cur)),
                      OP.set(cur, OP.get(nodeCount)),
                      OP.set(nodeCount, OP.add(OP.get(cur), OP.i32(1))),
                      OP.set(slotPtr, nodeAddr(OP.get(cur))),
                      OP.store32(OP.get(slotPtr), OP.or(OP.shl(OP.add(OP.get(j), OP.i32(1)), OP.i32(16)), OP.get(i)), 0),
                      OP.store32(OP.get(slotPtr), OP.get(pIdx), 4),
                      OP.store32(OP.get(slotPtr), OP.i32(-1), 8),
                      fHead_set(OP.get(Lcur), OP.get(cur)),
                      fTail_set(OP.get(Lcur), OP.get(cur)),
                      OP.br(0),
                    ]),
                  ]),
                ]),
              ]),
            ], [
              OP.set(MA, OP.sub(OP.get(mx), OP.get(C))),
              OP.set(MB, OP.add(OP.get(mx), OP.get(S))),
              OP.set(subEp, OP.add(OP.i32(1), OP.get(MA))),
              OP.if_(VOID, OP.lt_s(OP.get(subEp), OP.i32(1)), [OP.set(subEp, OP.i32(1))]),
              OP.set(nIds, tailsJ_get(OP.sub(OP.get(subEp), OP.i32(1)))),

              OP.set(p1, occStart_get(OP.get(lid))),
              OP.set(p2, occStart_get(OP.add(OP.get(lid), OP.i32(1)))),
              OP.set(id, occHi_get(OP.get(lid))),
              OP.block(VOID, [
                OP.loop(VOID, [
                  OP.br_if(1, OP.ge_u(OP.get(id), OP.get(p2))),
                  OP.br_if(1, OP.gt_s(OP.and(occB_get(OP.get(id)), OP.i32(0xffff)), OP.get(MB))),
                  OP.set(id, OP.add(OP.get(id), OP.i32(1))),
                  OP.br(0),
                ]),
              ]),
              occHi_set(OP.get(lid), OP.get(id)),

              OP.set(candIdx, OP.sub(OP.get(id), OP.i32(1))),
              OP.set(matched, OP.add(OP.get(Lcur), OP.i32(1))),
              OP.block(VOID, [
                OP.loop(VOID, [
                  OP.br_if(1, OP.or(OP.lt_s(OP.get(candIdx), OP.get(p1)), OP.lt_s(OP.get(matched), OP.get(subEp)))),
                  OP.set(stamp, occB_get(OP.get(candIdx))),
                  OP.set(j, OP.shr_u(OP.get(stamp), OP.i32(16))),
                  OP.set(my, OP.and(OP.get(stamp), OP.i32(0xffff))),
                  OP.br_if(1, OP.or(OP.le_s(OP.get(j), OP.get(nIds)), OP.lt_s(OP.get(my), OP.get(MA)))),

                  OP.set(tmpA, OP.select(OP.get(matched), OP.get(Lcur), OP.lt_s(OP.get(matched), OP.get(Lcur)))),
                  OP.if_(VOID, OP.ge_s(OP.get(tmpA), OP.get(subEp)), [
                    OP.set(tmpB, tailsJ_get(OP.get(tmpA))),
                    OP.if_(VOID, OP.le_s(OP.get(j), OP.get(tmpB)), [
                      OP.br_if(3, OP.eq(OP.sub(OP.get(tmpB), OP.get(nIds)), OP.sub(OP.get(tmpA), OP.sub(OP.get(subEp), OP.i32(1))))),
                      OP.set(rem, OP.sub(OP.get(tmpA), OP.i32(16))),
                      OP.if_(VOID, OP.ge_s(OP.get(rem), OP.sub(OP.get(subEp), OP.i32(1))), [
                        OP.set(mid, tailsJ_get(OP.get(rem))),
                        OP.if_(VOID, OP.and(OP.eq(OP.sub(OP.get(tmpB), OP.get(mid)), OP.i32(16)), OP.gt_s(OP.get(j), OP.get(mid))), [
                          OP.set(matched, OP.get(rem)),
                          OP.block(VOID, [
                            OP.loop(VOID, [
                              OP.set(candIdx, OP.sub(OP.get(candIdx), OP.i32(1))),
                              OP.br_if(1, OP.lt_s(OP.get(candIdx), OP.get(p1))),
                              OP.br_if(0, OP.gt_s(OP.shr_u(occB_get(OP.get(candIdx)), OP.i32(16)), OP.get(mid))),
                            ]),
                          ]),
                          OP.br(4),
                        ]),
                      ]),
                    ]),
                  ]),

                  OP.block(VOID, [
                    OP.set(lMin, OP.add(OP.i32(1), OP.sub(OP.get(my), OP.get(S)))),
                    OP.if_(VOID, OP.lt_s(OP.get(lMin), OP.get(subEp)), [OP.set(lMin, OP.get(subEp))]),
                    OP.br_if(0, OP.or(
                      OP.gt_s(OP.get(lMin), OP.get(matched)),
                      OP.ge_s(tailsJ_get(OP.sub(OP.get(lMin), OP.i32(1))), OP.get(j))
                    )),

                    OP.if_(VOID, OP.and(OP.gt_s(OP.get(matched), OP.get(Lcur)), OP.gt_s(OP.get(j), tailsJ_get(OP.get(Lcur)))), [
                      OP.set(Lcur, OP.add(OP.get(Lcur), OP.i32(1))),
                      OP.set(lo, OP.get(Lcur)),
                    ], [
                      OP.set(hi, OP.add(OP.i32(1), OP.select(OP.get(mx), OP.get(my), OP.lt_s(OP.get(mx), OP.get(my))))),
                      OP.if_(VOID, OP.gt_s(OP.get(hi), OP.get(Lcur)), [OP.set(hi, OP.get(Lcur))]),
                      OP.if_(VOID, OP.gt_s(OP.get(hi), OP.get(matched)), [OP.set(hi, OP.get(matched))]),
                      OP.set(lo, OP.get(lMin)),
                      OP.br_if(1, OP.gt_s(OP.get(lo), OP.get(hi))),
                      OP.set(rem, OP.sub(tailsJ_get(OP.get(hi)), OP.get(j))),
                      OP.if_(VOID, OP.eqz(OP.get(rem)), [
                        OP.set(lo, OP.get(hi)),
                      ], [
                        OP.if_(VOID, OP.gt_s(OP.get(rem), OP.i32(0)), [
                          OP.set(tmpA, OP.sub(OP.get(hi), OP.get(rem))),
                          OP.if_(VOID, OP.ge_s(OP.get(tmpA), OP.get(lo)), [
                            OP.set(tmpB, tailsJ_get(OP.get(tmpA))),
                            OP.if_(VOID, OP.eq(OP.get(tmpB), OP.get(j)), [
                              OP.set(lo, OP.get(tmpA)),
                              OP.set(hi, OP.get(tmpA)),
                            ], [
                              OP.set(lo, OP.add(OP.get(tmpA), OP.i32(1))),
                            ]),
                          ]),
                        ]),
                        OP.if_(VOID, OP.lt_s(OP.get(lo), OP.get(hi)), [
                          OP.set(tmpA, OP.add(OP.sub(OP.get(lo), OP.i32(1)), OP.sub(OP.get(j), tailsJ_get(OP.sub(OP.get(lo), OP.i32(1)))))),
                          OP.if_(VOID, OP.lt_s(OP.get(tmpA), OP.get(hi)), [OP.set(hi, OP.get(tmpA))]),
                          OP.block(VOID, [
                            OP.loop(VOID, [
                              OP.br_if(1, OP.ge_s(OP.get(lo), OP.get(hi))),
                              OP.set(mid, OP.shr_u(OP.add(OP.get(lo), OP.get(hi)), OP.i32(1))),
                              OP.if_(VOID, OP.ge_s(tailsJ_get(OP.get(mid)), OP.get(j)),
                                [OP.set(hi, OP.get(mid))],
                                [OP.set(lo, OP.add(OP.get(mid), OP.i32(1)))]
                              ),
                              OP.br(0),
                            ]),
                          ]),
                        ]),
                      ]),
                    ]),

                    OP.set(tmpA, tailsJ_get(OP.sub(OP.get(lo), OP.i32(1)))),
                    OP.block(VOID, [
                      OP.loop(VOID, [
                        OP.br_if(1, OP.le_s(OP.get(candIdx), OP.get(p1))),
                        OP.set(stamp, occB_get(OP.sub(OP.get(candIdx), OP.i32(1)))),
                        OP.set(tmpB, OP.shr_u(OP.get(stamp), OP.i32(16))),
                        OP.br_if(1, OP.le_s(OP.get(tmpB), OP.get(tmpA))),
                        OP.br_if(1, OP.lt_s(OP.and(OP.get(stamp), OP.i32(0xffff)), OP.get(MA))),
                        OP.set(j, OP.get(tmpB)),
                        OP.set(candIdx, OP.sub(OP.get(candIdx), OP.i32(1))),
                        OP.br(0),
                      ]),
                    ]),
                    OP.set(matched, OP.sub(OP.get(lo), OP.i32(1))),

                    OP.br_if(0, OP.le_s(tailsJ_get(OP.get(lo)), OP.get(j))),
                    tailsJ_set(OP.get(lo), OP.get(j)),

                    OP.set(pIdx, fHead_get(OP.sub(OP.get(lo), OP.i32(1)))),
                    OP.block(VOID, [
                      OP.loop(VOID, [
                        OP.br_if(1, OP.le_u(OP.shr_u(OP.load32(nodeAddr(OP.get(pIdx)), 0), OP.i32(16)), OP.get(j))),
                        OP.set(pIdx, OP.load32(nodeAddr(OP.get(pIdx)), 8)),
                        OP.br(0),
                      ]),
                    ]),

                    OP.if_(VOID, OP.ge_u(OP.get(nodeCount), OP.i32(MAX_NODES)), [OP.ret(OP.i32(-2))]),
                    OP.set(cur, OP.get(nodeCount)),
                    OP.set(nodeCount, OP.add(OP.get(cur), OP.i32(1))),
                    OP.set(slotPtr, nodeAddr(OP.get(cur))),
                    OP.store32(OP.get(slotPtr), OP.or(OP.shl(OP.add(OP.get(j), OP.i32(1)), OP.i32(16)), OP.get(i)), 0),
                    OP.store32(OP.get(slotPtr), OP.get(pIdx), 4),
                    OP.store32(OP.get(slotPtr), OP.i32(-1), 8),
                    OP.if_(VOID, OP.eq(fHead_get(OP.get(lo)), OP.i32(-1)), [
                      fHead_set(OP.get(lo), OP.get(cur)),
                      fTail_set(OP.get(lo), OP.get(cur)),
                    ], [
                      OP.store32(nodeAddr(fTail_get(OP.get(lo))), OP.get(cur), 8),
                      fTail_set(OP.get(lo), OP.get(cur)),
                    ]),
                  ]),
                  OP.set(candIdx, OP.sub(OP.get(candIdx), OP.i32(1))),
                  OP.br(0),
                ]),
              ]),
            ]),
            OP.set(mx, OP.add(OP.get(mx), OP.i32(1))),
          ]),
          OP.set(i, OP.add(OP.get(i), OP.i32(1))),
          OP.br(0),
        ]),
      ]),

      OP.if_(VOID, OP.gt_u(OP.get(Lcur), OP.i32(0)), [
        OP.set(cur, fHead_get(OP.get(Lcur))),
        OP.set(i, OP.get(Lcur)),
        OP.block(VOID, [
          OP.loop(VOID, [
            OP.br_if(1, OP.eqz(OP.get(i))),
            OP.set(i, OP.sub(OP.get(i), OP.i32(1))),
            OP.set(slotPtr, nodeAddr(OP.get(cur))),
            OP.set(stamp, OP.load32(OP.get(slotPtr), 0)),
            locA_set(OP.get(i), OP.and(OP.get(stamp), OP.i32(0xffff))),
            locB_set(OP.get(i), OP.sub(OP.shr_u(OP.get(stamp), OP.i32(16)), OP.i32(1))),
            OP.set(cur, OP.load32(OP.get(slotPtr), 4)),
            OP.br(0),
          ]),
        ]),
      ]),

      OP.set(p1, OP.i32(0)),
      OP.set(p2, OP.i32(0)),
      OP.set(i, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.ge_u(OP.get(i), OP.get(Lcur))),
          OP.set(mx, locA_get(OP.get(i))),
          OP.set(my, locB_get(OP.get(i))),
          OP.set(lo, OP.sub(OP.get(mx), OP.get(p1))),
          OP.set(hi, OP.sub(OP.get(my), OP.get(p2))),
          OP.if_(VOID, OP.or(OP.gt_u(OP.get(lo), OP.i32(0)), OP.gt_u(OP.get(hi), OP.i32(0))), [
            chgO_set(OP.get(chgCount), OP.add(OP.get(pre), OP.add(OP.get(px), OP.get(p1)))),
            chgP_set(OP.get(chgCount), OP.add(OP.get(pre), OP.add(OP.get(py), OP.get(p2)))),
            chgD_set(OP.get(chgCount), OP.get(lo)),
            chgI_set(OP.get(chgCount), OP.get(hi)),
            OP.set(chgCount, OP.add(OP.get(chgCount), OP.i32(1))),
          ]),
          OP.set(p1, OP.add(OP.get(mx), OP.i32(1))),
          OP.set(p2, OP.add(OP.get(my), OP.i32(1))),
          OP.set(i, OP.add(OP.get(i), OP.i32(1))),
          OP.br(0),
        ]),
      ]),
      OP.set(lo, OP.sub(OP.get(sn), OP.get(p1))),
      OP.set(hi, OP.sub(OP.get(sm), OP.get(p2))),
      OP.if_(VOID, OP.or(OP.gt_u(OP.get(lo), OP.i32(0)), OP.gt_u(OP.get(hi), OP.i32(0))), [
        chgO_set(OP.get(chgCount), OP.add(OP.get(pre), OP.add(OP.get(px), OP.get(p1)))),
        chgP_set(OP.get(chgCount), OP.add(OP.get(pre), OP.add(OP.get(py), OP.get(p2)))),
        chgD_set(OP.get(chgCount), OP.get(lo)),
        chgI_set(OP.get(chgCount), OP.get(hi)),
        OP.set(chgCount, OP.add(OP.get(chgCount), OP.i32(1))),
      ]),
      OP.ret(OP.get(chgCount)),
    ];
  });
  f.results = [I32];
  funcs.push(f);
}

// Func 5: solveAndEmit(outPos, isJsonMode) -> i32
{
  const localsSpec = [...new Array(38).fill(I32), I64];
  const f = makeFunc([I32, I32], localsSpec, (L) => {
    const [outPos, isJson] = [0, 1];
    let li = 0;
    const nFull = L[li++], oldBare = L[li++], mFull = L[li++], newBare = L[li++];
    const pre = L[li++], suf = L[li++], N = L[li++], M = L[li++];
    const p1 = L[li++], len1 = L[li++], p2 = L[li++], len2 = L[li++];
    const i = L[li++], j = L[li++], nextId = L[li++], epoch = L[li++];
    const h = L[li++], tag = L[li++], slot = L[li++], slotPtr = L[li++];
    const id = L[li++], candIdx = L[li++], bMatchable = L[li++], uLen = L[li++];
    const cLen = L[li++], lo = L[li++], hi = L[li++], mid = L[li++];
    const cur = L[li++], ax = L[li++], ay = L[li++], nx = L[li++];
    const ny = L[li++], chgCount = L[li++], eqRes = L[li++], tmpA = L[li++];
    const tmpB = L[li++], rem = L[li++];
    const h64 = L[li++];

    const offA_at = (idx) => OP.load32(OP.add(OP.i32(OFF_A), OP.shl(idx, OP.i32(2))));
    const offB_at = (idx) => OP.load32(OP.add(OP.i32(OFF_B), OP.shl(idx, OP.i32(2))));
    const ia_get = (idx) => OP.load16u(OP.add(OP.i32(IA), OP.shl(idx, OP.i32(1))));
    const ia_set = (idx, v) => OP.store16(OP.add(OP.i32(IA), OP.shl(idx, OP.i32(1))), v);
    const ib_get = (idx) => OP.load16u(OP.add(OP.i32(IB), OP.shl(idx, OP.i32(1))));
    const ib_set = (idx, v) => OP.store16(OP.add(OP.i32(IB), OP.shl(idx, OP.i32(1))), v);
    const idMetaAddr = (idx) => OP.add(OP.i32(ID_META), OP.shl(idx, OP.i32(3)));

    const tailsJ_get = (idx) => OP.load32(OP.add(OP.i32(TAILS_J), OP.shl(idx, OP.i32(2))));
    const tailsJ_set = (idx, v) => OP.store32(OP.add(OP.i32(TAILS_J), OP.shl(idx, OP.i32(2))), v);
    const fHead_get = (idx) => OP.load32(OP.add(OP.i32(FRONT_HEAD), OP.shl(idx, OP.i32(2))));
    const fHead_set = (idx, v) => OP.store32(OP.add(OP.i32(FRONT_HEAD), OP.shl(idx, OP.i32(2))), v);

    const prevU_get = (idx) => OP.load16u(OP.add(OP.i32(PREV_U), OP.shl(idx, OP.i32(1))));
    const prevU_set = (idx, v) => OP.store16(OP.add(OP.i32(PREV_U), OP.shl(idx, OP.i32(1))), v);
    const posBA_get = (idx) => OP.load16u(OP.add(OP.i32(LOCAL_A), OP.shl(idx, OP.i32(1))));
    const posBA_set = (idx, v) => OP.store16(OP.add(OP.i32(LOCAL_A), OP.shl(idx, OP.i32(1))), v);
    const ux_get = (idx) => OP.load16u(OP.add(OP.i32(UX), OP.shl(idx, OP.i32(1))));
    const ux_set = (idx, v) => OP.store16(OP.add(OP.i32(UX), OP.shl(idx, OP.i32(1))), v);
    const uy_get = (idx) => OP.load16u(OP.add(OP.i32(LOCAL_B), OP.shl(idx, OP.i32(1))));
    const uy_set = (idx, v) => OP.store16(OP.add(OP.i32(LOCAL_B), OP.shl(idx, OP.i32(1))), v);
    const mB8_get = (idx) => OP.load8u(OP.add(OP.i32(MATCH_B), idx));
    const mB8_set = (idx, v) => OP.store8(OP.add(OP.i32(MATCH_B), idx), v);
    const mA8_get = (idx) => OP.load8u(OP.add(OP.i32(MATCH_A), idx));
    const mA8_set = (idx, v) => OP.store8(OP.add(OP.i32(MATCH_A), idx), v);
    const krA_get = (idx) => OP.load16u(OP.add(OP.i32(KR_A), OP.shl(idx, OP.i32(1))));
    const krA_set = (idx, v) => OP.store16(OP.add(OP.i32(KR_A), OP.shl(idx, OP.i32(1))), v);
    const krB_get = (idx) => OP.load16u(OP.add(OP.i32(KR_B), OP.shl(idx, OP.i32(1))));
    const krB_set = (idx, v) => OP.store16(OP.add(OP.i32(KR_B), OP.shl(idx, OP.i32(1))), v);
    const certX_get = (idx) => OP.load16u(OP.add(OP.i32(CERT_X), OP.shl(idx, OP.i32(1))));
    const certX_set = (idx, v) => OP.store16(OP.add(OP.i32(CERT_X), OP.shl(idx, OP.i32(1))), v);
    const certY_get = (idx) => OP.load16u(OP.add(OP.i32(CERT_Y), OP.shl(idx, OP.i32(1))));
    const certY_set = (idx, v) => OP.store16(OP.add(OP.i32(CERT_Y), OP.shl(idx, OP.i32(1))), v);

    const chgO_get = (idx) => OP.load16u(OP.add(OP.i32(CHG_O), OP.shl(idx, OP.i32(1))));
    const chgO_set = (idx, v) => OP.store16(OP.add(OP.i32(CHG_O), OP.shl(idx, OP.i32(1))), v);
    const chgP_get = (idx) => OP.load16u(OP.add(OP.i32(CHG_P), OP.shl(idx, OP.i32(1))));
    const chgP_set = (idx, v) => OP.store16(OP.add(OP.i32(CHG_P), OP.shl(idx, OP.i32(1))), v);
    const chgD_get = (idx) => OP.load16u(OP.add(OP.i32(CHG_D), OP.shl(idx, OP.i32(1))));
    const chgD_set = (idx, v) => OP.store16(OP.add(OP.i32(CHG_D), OP.shl(idx, OP.i32(1))), v);
    const chgI_get = (idx) => OP.load16u(OP.add(OP.i32(CHG_I), OP.shl(idx, OP.i32(1))));
    const chgI_set = (idx, v) => OP.store16(OP.add(OP.i32(CHG_I), OP.shl(idx, OP.i32(1))), v);
    const hunkS_get = (idx) => OP.load16u(OP.add(OP.i32(HUNK_S), OP.shl(idx, OP.i32(1))));
    const hunkS_set = (idx, v) => OP.store16(OP.add(OP.i32(HUNK_S), OP.shl(idx, OP.i32(1))), v);
    const hunkE_get = (idx) => OP.load16u(OP.add(OP.i32(HUNK_E), OP.shl(idx, OP.i32(1))));
    const hunkE_set = (idx, v) => OP.store16(OP.add(OP.i32(HUNK_E), OP.shl(idx, OP.i32(1))), v);

    const pushChg = (oExpr, pExpr, dExpr, iExpr) => [
      chgO_set(OP.get(chgCount), oExpr),
      chgP_set(OP.get(chgCount), pExpr),
      chgD_set(OP.get(chgCount), dExpr),
      chgI_set(OP.get(chgCount), iExpr),
      OP.set(chgCount, OP.add(OP.get(chgCount), OP.i32(1))),
    ];

    const emitNL = () => OP.if_(VOID, OP.get(isJson), [
      OP.store16(OP.get(outPos), OP.i32(0x6e5c), 0, 0),
      OP.set(outPos, OP.add(OP.get(outPos), OP.i32(2))),
    ], [
      OP.store8(OP.get(outPos), OP.i32(0x0a)),
      OP.set(outPos, OP.add(OP.get(outPos), OP.i32(1))),
    ]);

    const emitBare = () => OP.if_(VOID, OP.get(isJson), [
      OP.store32(OP.get(outPos), OP.i32(0x5c256e5c), 0, 0),
      OP.store8(OP.get(outPos), OP.i32(0x6e), 4),
      OP.set(outPos, OP.add(OP.get(outPos), OP.i32(5))),
    ], [
      OP.store16(OP.get(outPos), OP.i32(0x250a), 0, 0),
      OP.store8(OP.get(outPos), OP.i32(0x0a), 2),
      OP.set(outPos, OP.add(OP.get(outPos), OP.i32(3))),
    ]);

    const emitSlice = () => [
      OP.if_(VOID, OP.le_u(OP.get(len1), OP.i32(16)), [
        OP.v128Store(OP.get(outPos), OP.v128Load(OP.get(p1))),
      ], [
        OP.if_(VOID, OP.le_u(OP.get(len1), OP.i32(64)), [
          OP.v128Store(OP.get(outPos), OP.v128Load(OP.get(p1))),
          OP.v128Store(OP.add(OP.get(outPos), OP.i32(16)), OP.v128Load(OP.add(OP.get(p1), OP.i32(16)))),
          OP.v128Store(OP.add(OP.get(outPos), OP.i32(32)), OP.v128Load(OP.add(OP.get(p1), OP.i32(32)))),
          OP.v128Store(OP.add(OP.get(outPos), OP.i32(48)), OP.v128Load(OP.add(OP.get(p1), OP.i32(48)))),
        ], [
          OP.memCopy(OP.get(outPos), OP.get(p1), OP.get(len1)),
        ]),
      ]),
      OP.set(outPos, OP.add(OP.get(outPos), OP.get(len1))),
    ];

    return [
      OP.set(nFull, OP.load32(OP.i32(ST_NFULL))),
      OP.set(oldBare, OP.load32(OP.i32(ST_OLDBARE))),
      OP.set(mFull, OP.load32(OP.i32(ST_MFULL))),
      OP.set(newBare, OP.load32(OP.i32(ST_NEWBARE))),

      // Step 1: Common Prefix & Common Suffix
      OP.set(pre, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.or(OP.ge_u(OP.get(pre), OP.get(nFull)), OP.ge_u(OP.get(pre), OP.get(mFull)))),
          OP.set(p1, offA_at(OP.get(pre))),
          OP.set(len1, OP.sub(offA_at(OP.add(OP.get(pre), OP.i32(1))), OP.get(p1))),
          OP.set(p2, offB_at(OP.get(pre))),
          OP.set(len2, OP.sub(offB_at(OP.add(OP.get(pre), OP.i32(1))), OP.get(p2))),
          OP.br_if(1, OP.ne(OP.get(len1), OP.get(len2))),
          ...inlineMemEq(p1, p2, len1, eqRes, tmpA, tmpB, rem),
          OP.br_if(1, OP.eqz(OP.get(eqRes))),
          OP.set(pre, OP.add(OP.get(pre), OP.i32(1))),
          OP.br(0),
        ]),
      ]),

      OP.set(suf, OP.i32(0)),
      OP.set(N, OP.sub(OP.get(nFull), OP.get(pre))),
      OP.set(M, OP.sub(OP.get(mFull), OP.get(pre))),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.or(OP.ge_u(OP.get(suf), OP.get(N)), OP.ge_u(OP.get(suf), OP.get(M)))),
          OP.set(i, OP.sub(OP.sub(OP.get(nFull), OP.i32(1)), OP.get(suf))),
          OP.set(j, OP.sub(OP.sub(OP.get(mFull), OP.i32(1)), OP.get(suf))),
          OP.set(p1, offA_at(OP.get(i))),
          OP.set(len1, OP.sub(offA_at(OP.add(OP.get(i), OP.i32(1))), OP.get(p1))),
          OP.set(p2, offB_at(OP.get(j))),
          OP.set(len2, OP.sub(offB_at(OP.add(OP.get(j), OP.i32(1))), OP.get(p2))),
          OP.br_if(1, OP.ne(OP.get(len1), OP.get(len2))),
          ...inlineMemEq(p1, p2, len1, eqRes, tmpA, tmpB, rem),
          OP.br_if(1, OP.eqz(OP.get(eqRes))),
          OP.set(suf, OP.add(OP.get(suf), OP.i32(1))),
          OP.br(0),
        ]),
      ]),
      OP.set(N, OP.sub(OP.get(N), OP.get(suf))),
      OP.set(M, OP.sub(OP.get(M), OP.get(suf))),

      OP.set(chgCount, OP.i32(0)),

      OP.if_(VOID, OP.or(OP.eqz(OP.get(N)), OP.eqz(OP.get(M))), [
        OP.if_(VOID, OP.or(OP.gt_u(OP.get(N), OP.i32(0)), OP.gt_u(OP.get(M), OP.i32(0))), [
          ...pushChg(OP.get(pre), OP.get(pre), OP.get(N), OP.get(M)),
        ]),
      ], [
        // Step 2A: Hash A[0..N-1] with 8-byte interleaved ID_META
        OP.set(epoch, OP.add(OP.load32(OP.i32(ST_EPOCH)), OP.i32(1))),
        OP.if_(VOID, OP.ge_u(OP.get(epoch), OP.i32(256)), [
          OP.memFill(OP.i32(HT_PTR), OP.i32(0), OP.i32(HT_SLOTS * 4)),
          OP.set(epoch, OP.i32(1)),
        ]),
        OP.store32(OP.i32(ST_EPOCH), OP.get(epoch)),

        OP.set(nextId, OP.i32(0)),
        OP.set(i, OP.i32(0)),
        OP.block(VOID, [
          OP.loop(VOID, [
            OP.br_if(1, OP.ge_u(OP.get(i), OP.get(N))),
            OP.set(candIdx, OP.add(OP.get(pre), OP.get(i))),
            OP.set(p1, offA_at(OP.get(candIdx))),
            OP.set(len1, OP.sub(offA_at(OP.add(OP.get(candIdx), OP.i32(1))), OP.get(p1))),
            ...inlineHash(p1, len1, h, h64),
            OP.set(tag, OP.or(OP.shl(OP.get(epoch), OP.i32(24)), OP.and(OP.get(h), OP.i32(0x00ff0000)))),
            OP.set(slot, OP.and(OP.get(h), OP.i32(HT_MASK))),

            OP.block(VOID, [
              OP.loop(VOID, [
                OP.set(slotPtr, OP.add(OP.i32(HT_PTR), OP.shl(OP.get(slot), OP.i32(2)))),
                OP.set(p2, OP.load32(OP.get(slotPtr), 0)),
                OP.if_(VOID, OP.ne(OP.shr_u(OP.get(p2), OP.i32(24)), OP.get(epoch)), [
                  OP.if_(VOID, OP.ge_u(OP.get(nextId), OP.i32(MAX_DISTINCT)), [OP.ret(OP.i32(-2))]),
                  OP.set(id, OP.get(nextId)),
                  OP.set(nextId, OP.add(OP.get(id), OP.i32(1))),
                  OP.store32(OP.get(slotPtr), OP.or(OP.get(tag), OP.get(id)), 0),
                  OP.store64u(idMetaAddr(OP.get(id)), OP.or64(OP.ext32u(OP.get(i)), OP.i64(0x10000n))),
                  OP.br(2),
                ]),
                OP.if_(VOID, OP.eq(OP.and(OP.get(p2), OP.i32(-65536)), OP.get(tag)), [
                  OP.set(id, OP.and(OP.get(p2), OP.i32(0xffff))),
                  OP.set(slotPtr, idMetaAddr(OP.get(id))),
                  OP.set(candIdx, OP.add(OP.get(pre), OP.load16u(OP.get(slotPtr), 0))),
                  OP.set(p2, offA_at(OP.get(candIdx))),
                  OP.set(len2, OP.sub(offA_at(OP.add(OP.get(candIdx), OP.i32(1))), OP.get(p2))),
                  OP.if_(VOID, OP.eq(OP.get(len1), OP.get(len2)), [
                    ...inlineMemEq(p1, p2, len1, eqRes, tmpA, tmpB, rem),
                    OP.if_(VOID, OP.get(eqRes), [
                      OP.store16(OP.get(slotPtr), OP.add(OP.load16u(OP.get(slotPtr), 2), OP.i32(1)), 2),
                      OP.br(4),
                    ]),
                  ]),
                ]),
                OP.set(slot, OP.and(OP.add(OP.get(slot), OP.i32(1)), OP.i32(HT_MASK))),
                OP.br(0),
              ]),
            ]),
            ia_set(OP.get(i), OP.get(id)),
            OP.set(i, OP.add(OP.get(i), OP.i32(1))),
            OP.br(0),
          ]),
        ]),

        // Step 2B: Probe B[0..M-1] + 64B Contiguous SIMD Byte-Stream Block-Sync!
        OP.set(bMatchable, OP.i32(0)),
        OP.set(j, OP.i32(0)),
        OP.block(VOID, [
          OP.loop(VOID, [
            OP.br_if(1, OP.ge_u(OP.get(j), OP.get(M))),
            OP.set(candIdx, OP.add(OP.get(pre), OP.get(j))),
            OP.set(p1, offB_at(OP.get(candIdx))),
            OP.set(len1, OP.sub(offB_at(OP.add(OP.get(candIdx), OP.i32(1))), OP.get(p1))),
            ...inlineHash(p1, len1, h, h64),
            OP.set(tag, OP.or(OP.shl(OP.get(epoch), OP.i32(24)), OP.and(OP.get(h), OP.i32(0x00ff0000)))),
            OP.set(slot, OP.and(OP.get(h), OP.i32(HT_MASK))),
            OP.set(id, OP.i32(0xffff)),

            OP.block(VOID, [
              OP.loop(VOID, [
                OP.set(slotPtr, OP.add(OP.i32(HT_PTR), OP.shl(OP.get(slot), OP.i32(2)))),
                OP.set(p2, OP.load32(OP.get(slotPtr), 0)),
                OP.br_if(1, OP.ne(OP.shr_u(OP.get(p2), OP.i32(24)), OP.get(epoch))),
                OP.if_(VOID, OP.eq(OP.and(OP.get(p2), OP.i32(-65536)), OP.get(tag)), [
                  OP.set(uLen, OP.and(OP.get(p2), OP.i32(0xffff))),
                  OP.set(slotPtr, idMetaAddr(OP.get(uLen))),
                  OP.set(candIdx, OP.add(OP.get(pre), OP.load16u(OP.get(slotPtr), 0))),
                  OP.set(p2, offA_at(OP.get(candIdx))),
                  OP.set(len2, OP.sub(offA_at(OP.add(OP.get(candIdx), OP.i32(1))), OP.get(p2))),
                  OP.if_(VOID, OP.eq(OP.get(len1), OP.get(len2)), [
                    ...inlineMemEq(p1, p2, len1, eqRes, tmpA, tmpB, rem),
                    OP.if_(VOID, OP.get(eqRes), [
                      OP.set(id, OP.get(uLen)),
                      OP.store32(OP.get(slotPtr), OP.or(OP.shl(OP.get(j), OP.i32(16)), OP.add(OP.load16u(OP.get(slotPtr), 4), OP.i32(1))), 4),
                      OP.set(bMatchable, OP.add(OP.get(bMatchable), OP.i32(1))),
                      OP.br(4),
                    ]),
                  ]),
                ]),
                OP.set(slot, OP.and(OP.add(OP.get(slot), OP.i32(1)), OP.i32(HT_MASK))),
                OP.br(0),
              ]),
            ]),
            ib_set(OP.get(j), OP.get(id)),

            OP.if_(VOID, OP.ne(OP.get(id), OP.i32(0xffff)), [
              OP.set(slotPtr, idMetaAddr(OP.get(id))),
              OP.if_(VOID, OP.eq(OP.load16u(OP.get(slotPtr), 2), OP.i32(1)), [
                OP.set(i, OP.load16u(OP.get(slotPtr), 0)),
                OP.if_(VOID, OP.and(
                  OP.lt_u(OP.add(OP.get(i), OP.i32(2)), OP.get(N)),
                  OP.lt_u(OP.add(OP.get(j), OP.i32(2)), OP.get(M))
                ), [
                  OP.set(ax, OP.add(OP.get(pre), OP.add(OP.get(i), OP.i32(1)))),
                  OP.set(ay, OP.add(OP.get(pre), OP.add(OP.get(j), OP.i32(1)))),
                  OP.set(p2, offA_at(OP.get(ax))),
                  OP.set(p1, offB_at(OP.get(ay))),
                  OP.set(len2, OP.sub(offA_at(OP.add(OP.get(pre), OP.sub(OP.get(N), OP.i32(1)))), OP.get(p2))),
                  OP.set(len1, OP.sub(offB_at(OP.add(OP.get(pre), OP.sub(OP.get(M), OP.i32(1)))), OP.get(p1))),
                  OP.set(rem, OP.select(OP.get(len1), OP.get(len2), OP.lt_u(OP.get(len1), OP.get(len2)))),
                  OP.set(tmpA, OP.i32(0)),
                  OP.block(VOID, [
                    OP.block(VOID, [
                      OP.loop(VOID, [
                        OP.br_if(1, OP.gt_u(OP.add(OP.get(tmpA), OP.i32(64)), OP.get(rem))),
                        OP.br_if(1, OP.v128AnyTrue(OP.v128Or(
                          OP.v128Or(
                            OP.v128Xor(OP.v128Load(OP.add(OP.get(p1), OP.get(tmpA)), 0), OP.v128Load(OP.add(OP.get(p2), OP.get(tmpA)), 0)),
                            OP.v128Xor(OP.v128Load(OP.add(OP.get(p1), OP.get(tmpA)), 16), OP.v128Load(OP.add(OP.get(p2), OP.get(tmpA)), 16))
                          ),
                          OP.v128Or(
                            OP.v128Xor(OP.v128Load(OP.add(OP.get(p1), OP.get(tmpA)), 32), OP.v128Load(OP.add(OP.get(p2), OP.get(tmpA)), 32)),
                            OP.v128Xor(OP.v128Load(OP.add(OP.get(p1), OP.get(tmpA)), 48), OP.v128Load(OP.add(OP.get(p2), OP.get(tmpA)), 48))
                          )
                        ))),
                        OP.set(tmpA, OP.add(OP.get(tmpA), OP.i32(64))),
                        OP.br(0),
                      ]),
                    ]),
                    OP.loop(VOID, [
                      OP.br_if(1, OP.ge_u(OP.get(tmpA), OP.get(rem))),
                      OP.set(eqRes, OP.i8x16Bitmask(OP.i8x16Eq(
                        OP.v128Load(OP.add(OP.get(p1), OP.get(tmpA))),
                        OP.v128Load(OP.add(OP.get(p2), OP.get(tmpA)))
                      ))),
                      OP.if_(VOID, OP.ne(OP.get(eqRes), OP.i32(0xffff)), [
                        OP.set(tmpA, OP.add(OP.get(tmpA), OP.ctz(OP.xor(OP.get(eqRes), OP.i32(0xffff))))),
                        OP.if_(VOID, OP.gt_u(OP.get(tmpA), OP.get(rem)), [OP.set(tmpA, OP.get(rem))]),
                        OP.br(2),
                      ]),
                      OP.set(tmpA, OP.add(OP.get(tmpA), OP.i32(16))),
                      OP.if_(VOID, OP.gt_u(OP.get(tmpA), OP.get(rem)), [
                        OP.set(tmpA, OP.get(rem)),
                        OP.br(2),
                      ]),
                      OP.br(0),
                    ]),
                  ]),
                  OP.set(tmpB, OP.add(OP.get(p1), OP.get(tmpA))),
                  OP.block(VOID, [
                    OP.loop(VOID, [
                      OP.br_if(1, OP.or(
                        OP.ge_u(OP.add(OP.get(i), OP.i32(2)), OP.get(N)),
                        OP.ge_u(OP.add(OP.get(j), OP.i32(2)), OP.get(M))
                      )),
                      OP.br_if(1, OP.gt_u(offB_at(OP.add(OP.get(ay), OP.i32(1))), OP.get(tmpB))),
                      OP.set(i, OP.add(OP.get(i), OP.i32(1))),
                      OP.set(j, OP.add(OP.get(j), OP.i32(1))),
                      OP.set(ay, OP.add(OP.get(ay), OP.i32(1))),
                      OP.set(id, ia_get(OP.get(i))),
                      ib_set(OP.get(j), OP.get(id)),
                      OP.set(slotPtr, idMetaAddr(OP.get(id))),
                      OP.store32(OP.get(slotPtr), OP.or(OP.shl(OP.get(j), OP.i32(16)), OP.add(OP.load16u(OP.get(slotPtr), 4), OP.i32(1))), 4),
                      OP.set(bMatchable, OP.add(OP.get(bMatchable), OP.i32(1))),
                      OP.br(0),
                    ]),
                  ]),
                ]),
              ]),
            ]),

            OP.set(j, OP.add(OP.get(j), OP.i32(1))),
            OP.br(0),
          ]),
        ]),

        OP.if_(VOID, OP.eqz(OP.get(bMatchable)), [
          ...pushChg(OP.get(pre), OP.get(pre), OP.get(N), OP.get(M)),
        ], [
          // Step 2C: Unique (1,1)-LIS + L1-u8 Zero-Chase 2-Sided Kadane-Phi Certification!
          OP.set(uLen, OP.i32(0)),
          tailsJ_set(OP.i32(0), OP.i32(-1)),
          fHead_set(OP.i32(0), OP.i32(0xffff)),
          OP.set(i, OP.i32(0)),
          OP.block(VOID, [
            OP.loop(VOID, [
              OP.br_if(1, OP.ge_u(OP.get(i), OP.get(N))),
              OP.set(slotPtr, idMetaAddr(ia_get(OP.get(i)))),
              OP.if_(VOID, OP.eq(OP.load32(OP.get(slotPtr), 2), OP.i32(0x00010001)), [
                OP.set(j, OP.load16u(OP.get(slotPtr), 6)),
                posBA_set(OP.get(i), OP.get(j)),
                OP.if_(VOID, OP.gt_s(OP.get(j), tailsJ_get(OP.get(uLen))), [
                  OP.set(uLen, OP.add(OP.get(uLen), OP.i32(1))),
                  OP.set(lo, OP.get(uLen)),
                ], [
                  OP.set(lo, OP.i32(1)),
                  OP.set(hi, OP.get(uLen)),
                  OP.block(VOID, [
                    OP.loop(VOID, [
                      OP.br_if(1, OP.ge_s(OP.get(lo), OP.get(hi))),
                      OP.set(mid, OP.shr_u(OP.add(OP.get(lo), OP.get(hi)), OP.i32(1))),
                      OP.if_(VOID, OP.ge_s(tailsJ_get(OP.get(mid)), OP.get(j)),
                        [OP.set(hi, OP.get(mid))],
                        [OP.set(lo, OP.add(OP.get(mid), OP.i32(1)))]
                      ),
                      OP.br(0),
                    ]),
                  ]),
                ]),
                tailsJ_set(OP.get(lo), OP.get(j)),
                prevU_set(OP.get(i), fHead_get(OP.sub(OP.get(lo), OP.i32(1)))),
                fHead_set(OP.get(lo), OP.get(i)),
              ]),
              OP.set(i, OP.add(OP.get(i), OP.i32(1))),
              OP.br(0),
            ]),
          ]),

          OP.set(cLen, OP.i32(0)),
          OP.if_(VOID, OP.gt_u(OP.get(uLen), OP.i32(0)), [
            OP.memFill(OP.i32(MATCH_B), OP.i32(0), OP.get(N)),
            OP.memFill(OP.i32(MATCH_A), OP.i32(0), OP.get(M)),

            // Backtrack (1,1)-LIS into UX[0..uLen-1] and mark u8 tag = 2 (weight -1)
            OP.set(cur, fHead_get(OP.get(uLen))),
            OP.set(i, OP.get(uLen)),
            OP.block(VOID, [
              OP.loop(VOID, [
                OP.br_if(1, OP.eqz(OP.get(i))),
                OP.set(i, OP.sub(OP.get(i), OP.i32(1))),
                ux_set(OP.get(i), OP.get(cur)),
                OP.set(j, posBA_get(OP.get(cur))),
                uy_set(OP.get(i), OP.get(j)),
                mB8_set(OP.get(cur), OP.i32(2)),
                mA8_set(OP.get(j), OP.i32(2)),
                OP.set(cur, prevU_get(OP.get(cur))),
                OP.br(0),
              ]),
            ]),

            // Extend prefix, suffix, and 2-pointer greedy inside each gap with u8 tag = 1 (weight 0)
            OP.set(ax, OP.i32(0)),
            OP.set(ay, OP.i32(0)),
            OP.set(i, OP.i32(0)),
            OP.block(VOID, [
              OP.loop(VOID, [
                OP.br_if(1, OP.gt_u(OP.get(i), OP.get(uLen))),
                OP.if_(VOID, OP.lt_u(OP.get(i), OP.get(uLen)), [
                  OP.set(nx, ux_get(OP.get(i))),
                  OP.set(ny, uy_get(OP.get(i))),
                ], [
                  OP.set(nx, OP.get(N)),
                  OP.set(ny, OP.get(M)),
                ]),
                OP.block(VOID, [
                  OP.loop(VOID, [
                    OP.br_if(1, OP.or(OP.ge_u(OP.get(ax), OP.get(nx)), OP.ge_u(OP.get(ay), OP.get(ny)))),
                    OP.br_if(1, OP.ne(ia_get(OP.get(ax)), ib_get(OP.get(ay)))),
                    mB8_set(OP.get(ax), OP.i32(1)),
                    mA8_set(OP.get(ay), OP.i32(1)),
                    OP.set(ax, OP.add(OP.get(ax), OP.i32(1))),
                    OP.set(ay, OP.add(OP.get(ay), OP.i32(1))),
                    OP.br(0),
                  ]),
                ]),
                OP.set(lo, OP.get(nx)),
                OP.set(hi, OP.get(ny)),
                OP.block(VOID, [
                  OP.loop(VOID, [
                    OP.br_if(1, OP.or(OP.le_u(OP.get(lo), OP.get(ax)), OP.le_u(OP.get(hi), OP.get(ay)))),
                    OP.br_if(1, OP.ne(ia_get(OP.sub(OP.get(lo), OP.i32(1))), ib_get(OP.sub(OP.get(hi), OP.i32(1))))),
                    OP.set(lo, OP.sub(OP.get(lo), OP.i32(1))),
                    OP.set(hi, OP.sub(OP.get(hi), OP.i32(1))),
                    mB8_set(OP.get(lo), OP.i32(1)),
                    mA8_set(OP.get(hi), OP.i32(1)),
                    OP.br(0),
                  ]),
                ]),
                OP.block(VOID, [
                  OP.loop(VOID, [
                    OP.br_if(1, OP.or(OP.ge_u(OP.get(ax), OP.get(lo)), OP.ge_u(OP.get(ay), OP.get(hi)))),
                    OP.if_(VOID, OP.eq(ia_get(OP.get(ax)), ib_get(OP.get(ay))), [
                      mB8_set(OP.get(ax), OP.i32(1)),
                      mA8_set(OP.get(ay), OP.i32(1)),
                      OP.set(ax, OP.add(OP.get(ax), OP.i32(1))),
                      OP.set(ay, OP.add(OP.get(ay), OP.i32(1))),
                    ], [
                      OP.if_(VOID, OP.gt_s(OP.sub(OP.get(lo), OP.get(ax)), OP.sub(OP.get(hi), OP.get(ay))),
                        [OP.set(ax, OP.add(OP.get(ax), OP.i32(1)))],
                        [OP.set(ay, OP.add(OP.get(ay), OP.i32(1)))]
                      ),
                    ]),
                    OP.br(0),
                  ]),
                ]),
                OP.set(ax, OP.add(OP.get(nx), OP.i32(1))),
                OP.set(ay, OP.add(OP.get(ny), OP.i32(1))),
                OP.set(i, OP.add(OP.get(i), OP.i32(1))),
                OP.br(0),
              ]),
            ]),

            // Forward + Backward L1-u8 Kadane-Phi on A (ID_META touched ONLY on m == 0!)
            OP.set(h, OP.i32(0)),
            OP.set(i, OP.i32(0)),
            OP.block(VOID, [
              OP.loop(VOID, [
                OP.br_if(1, OP.ge_u(OP.get(i), OP.get(N))),
                krA_set(OP.get(i), OP.get(h)),
                OP.set(tag, mB8_get(OP.get(i))),
                OP.if_(VOID, OP.eqz(OP.get(tag)), [
                  OP.if_(VOID, OP.ne(OP.load16u(idMetaAddr(ia_get(OP.get(i))), 4), OP.i32(0)), [
                    mB8_set(OP.get(i), OP.i32(3)),
                    OP.set(h, OP.add(OP.get(h), OP.i32(1))),
                  ]),
                ], [
                  OP.if_(VOID, OP.and(OP.eq(OP.get(tag), OP.i32(2)), OP.gt_s(OP.get(h), OP.i32(0))), [
                    OP.set(h, OP.sub(OP.get(h), OP.i32(1))),
                  ]),
                ]),
                OP.set(i, OP.add(OP.get(i), OP.i32(1))),
                OP.br(0),
              ]),
            ]),
            OP.set(h, OP.i32(0)),
            OP.set(i, OP.get(N)),
            OP.block(VOID, [
              OP.loop(VOID, [
                OP.br_if(1, OP.eqz(OP.get(i))),
                OP.set(i, OP.sub(OP.get(i), OP.i32(1))),
                OP.if_(VOID, OP.ne(OP.get(h), OP.i32(0)), [krA_set(OP.get(i), OP.i32(1))]),
                OP.set(tag, mB8_get(OP.get(i))),
                OP.if_(VOID, OP.eq(OP.get(tag), OP.i32(3)), [
                  OP.set(h, OP.add(OP.get(h), OP.i32(1))),
                ], [
                  OP.if_(VOID, OP.and(OP.eq(OP.get(tag), OP.i32(2)), OP.gt_s(OP.get(h), OP.i32(0))), [
                    OP.set(h, OP.sub(OP.get(h), OP.i32(1))),
                  ]),
                ]),
                OP.br(0),
              ]),
            ]),

            // Forward + Backward L1-u8 Kadane-Phi on B (ZERO ID_META lookups!)
            OP.set(h, OP.i32(0)),
            OP.set(j, OP.i32(0)),
            OP.block(VOID, [
              OP.loop(VOID, [
                OP.br_if(1, OP.ge_u(OP.get(j), OP.get(M))),
                krB_set(OP.get(j), OP.get(h)),
                OP.set(tag, mA8_get(OP.get(j))),
                OP.if_(VOID, OP.eqz(OP.get(tag)), [
                  OP.if_(VOID, OP.ne(ib_get(OP.get(j)), OP.i32(0xffff)), [
                    mA8_set(OP.get(j), OP.i32(3)),
                    OP.set(h, OP.add(OP.get(h), OP.i32(1))),
                  ]),
                ], [
                  OP.if_(VOID, OP.and(OP.eq(OP.get(tag), OP.i32(2)), OP.gt_s(OP.get(h), OP.i32(0))), [
                    OP.set(h, OP.sub(OP.get(h), OP.i32(1))),
                  ]),
                ]),
                OP.set(j, OP.add(OP.get(j), OP.i32(1))),
                OP.br(0),
              ]),
            ]),
            OP.set(h, OP.i32(0)),
            OP.set(j, OP.get(M)),
            OP.block(VOID, [
              OP.loop(VOID, [
                OP.br_if(1, OP.eqz(OP.get(j))),
                OP.set(j, OP.sub(OP.get(j), OP.i32(1))),
                OP.if_(VOID, OP.ne(OP.get(h), OP.i32(0)), [krB_set(OP.get(j), OP.i32(1))]),
                OP.set(tag, mA8_get(OP.get(j))),
                OP.if_(VOID, OP.eq(OP.get(tag), OP.i32(3)), [
                  OP.set(h, OP.add(OP.get(h), OP.i32(1))),
                ], [
                  OP.if_(VOID, OP.and(OP.eq(OP.get(tag), OP.i32(2)), OP.gt_s(OP.get(h), OP.i32(0))), [
                    OP.set(h, OP.sub(OP.get(h), OP.i32(1))),
                  ]),
                ]),
                OP.br(0),
              ]),
            ]),

            // Extract certified bridges into CERT_X / CERT_Y
            OP.set(i, OP.i32(0)),
            OP.block(VOID, [
              OP.loop(VOID, [
                OP.br_if(1, OP.ge_u(OP.get(i), OP.get(uLen))),
                OP.set(ax, ux_get(OP.get(i))),
                OP.set(ay, uy_get(OP.get(i))),
                OP.if_(VOID, OP.or(OP.eqz(krA_get(OP.get(ax))), OP.eqz(krB_get(OP.get(ay)))), [
                  certX_set(OP.get(cLen), OP.get(ax)),
                  certY_set(OP.get(cLen), OP.get(ay)),
                  OP.set(cLen, OP.add(OP.get(cLen), OP.i32(1))),
                ]),
                OP.set(i, OP.add(OP.get(i), OP.i32(1))),
                OP.br(0),
              ]),
            ]),
          ]),
          certX_set(OP.get(cLen), OP.get(N)),
          certY_set(OP.get(cLen), OP.get(M)),
          OP.set(cLen, OP.add(OP.get(cLen), OP.i32(1))),

          // Step 2D: Solve uncertified subproblems between certified bridges!
          OP.set(ax, OP.i32(0)),
          OP.set(ay, OP.i32(0)),
          OP.set(slot, OP.i32(0)),
          OP.block(VOID, [
            OP.loop(VOID, [
              OP.br_if(1, OP.ge_u(OP.get(slot), OP.get(cLen))),
              OP.set(nx, certX_get(OP.get(slot))),
              OP.set(ny, certY_get(OP.get(slot))),

              OP.block(VOID, [
                OP.loop(VOID, [
                  OP.br_if(1, OP.or(OP.ge_u(OP.get(ax), OP.get(nx)), OP.ge_u(OP.get(ay), OP.get(ny)))),
                  OP.br_if(1, OP.ne(ia_get(OP.get(ax)), ib_get(OP.get(ay)))),
                  OP.set(ax, OP.add(OP.get(ax), OP.i32(1))),
                  OP.set(ay, OP.add(OP.get(ay), OP.i32(1))),
                  OP.br(0),
                ]),
              ]),

              OP.set(lo, OP.sub(OP.get(nx), OP.get(ax))),
              OP.set(hi, OP.sub(OP.get(ny), OP.get(ay))),
              OP.if_(VOID, OP.or(OP.eqz(OP.get(lo)), OP.eqz(OP.get(hi))), [
                OP.if_(VOID, OP.or(OP.gt_u(OP.get(lo), OP.i32(0)), OP.gt_u(OP.get(hi), OP.i32(0))), [
                  ...pushChg(
                    OP.add(OP.get(pre), OP.get(ax)),
                    OP.add(OP.get(pre), OP.get(ay)),
                    OP.get(lo),
                    OP.get(hi)
                  ),
                ]),
              ], [
                OP.if_(VOID, OP.eq(OP.get(lo), OP.i32(1)), [
                  OP.set(id, ia_get(OP.get(ax))),
                  OP.set(j, OP.add(OP.get(ay), OP.i32(1))),
                  OP.set(cur, OP.i32(-1)),
                  OP.block(VOID, [
                    OP.loop(VOID, [
                      OP.br_if(1, OP.ge_u(OP.get(j), OP.get(ny))),
                      OP.if_(VOID, OP.eq(ib_get(OP.get(j)), OP.get(id)), [
                        OP.set(cur, OP.get(j)),
                        OP.br(2),
                      ]),
                      OP.set(j, OP.add(OP.get(j), OP.i32(1))),
                      OP.br(0),
                    ]),
                  ]),
                  OP.if_(VOID, OP.lt_s(OP.get(cur), OP.i32(0)), [
                    ...pushChg(OP.add(OP.get(pre), OP.get(ax)), OP.add(OP.get(pre), OP.get(ay)), OP.i32(1), OP.get(hi)),
                  ], [
                    ...pushChg(OP.add(OP.get(pre), OP.get(ax)), OP.add(OP.get(pre), OP.get(ay)), OP.i32(0), OP.sub(OP.get(cur), OP.get(ay))),
                    OP.if_(VOID, OP.gt_u(OP.get(ny), OP.add(OP.get(cur), OP.i32(1))), [
                      ...pushChg(
                        OP.add(OP.get(pre), OP.add(OP.get(ax), OP.i32(1))),
                        OP.add(OP.get(pre), OP.add(OP.get(cur), OP.i32(1))),
                        OP.i32(0),
                        OP.sub(OP.sub(OP.get(ny), OP.get(cur)), OP.i32(1))
                      ),
                    ]),
                  ]),
                ], [
                  OP.if_(VOID, OP.eq(OP.get(hi), OP.i32(1)), [
                    OP.set(id, ib_get(OP.get(ay))),
                    OP.set(cur, OP.i32(-1)),
                    OP.if_(VOID, OP.ne(OP.get(id), OP.i32(0xffff)), [
                      OP.set(i, OP.add(OP.get(ax), OP.i32(1))),
                      OP.block(VOID, [
                        OP.loop(VOID, [
                          OP.br_if(1, OP.ge_u(OP.get(i), OP.get(nx))),
                          OP.if_(VOID, OP.eq(ia_get(OP.get(i)), OP.get(id)), [
                            OP.set(cur, OP.get(i)),
                            OP.br(2),
                          ]),
                          OP.set(i, OP.add(OP.get(i), OP.i32(1))),
                          OP.br(0),
                        ]),
                      ]),
                    ]),
                    OP.if_(VOID, OP.lt_s(OP.get(cur), OP.i32(0)), [
                      ...pushChg(OP.add(OP.get(pre), OP.get(ax)), OP.add(OP.get(pre), OP.get(ay)), OP.get(lo), OP.i32(1)),
                    ], [
                      ...pushChg(OP.add(OP.get(pre), OP.get(ax)), OP.add(OP.get(pre), OP.get(ay)), OP.sub(OP.get(cur), OP.get(ax)), OP.i32(0)),
                      OP.if_(VOID, OP.gt_u(OP.get(nx), OP.add(OP.get(cur), OP.i32(1))), [
                        ...pushChg(
                          OP.add(OP.get(pre), OP.add(OP.get(cur), OP.i32(1))),
                          OP.add(OP.get(pre), OP.add(OP.get(ay), OP.i32(1))),
                          OP.sub(OP.sub(OP.get(nx), OP.get(cur)), OP.i32(1)),
                          OP.i32(0)
                        ),
                      ]),
                    ]),
                  ], [
                    OP.set(chgCount, OP.call(4, OP.get(ax), OP.get(nx), OP.get(ay), OP.get(ny), OP.get(pre), OP.get(chgCount))),
                    OP.if_(VOID, OP.lt_s(OP.get(chgCount), OP.i32(0)), [OP.ret(OP.get(chgCount))]),
                  ]),
                ]),
              ]),

              OP.set(ax, OP.add(OP.get(nx), OP.i32(1))),
              OP.set(ay, OP.add(OP.get(ny), OP.i32(1))),
              OP.set(slot, OP.add(OP.get(slot), OP.i32(1))),
              OP.br(0),
            ]),
          ]),
        ]),
      ]),

      // Step 3: Merge hunks & emit patch
      OP.set(tmpA, OP.i32(0)),
      OP.set(tmpB, OP.i32(0)),
      OP.set(uLen, OP.i32(0)),
      OP.if_(VOID, OP.gt_u(OP.get(chgCount), OP.i32(0)), [
        hunkS_set(OP.i32(0), OP.i32(0)),
        hunkE_set(OP.i32(0), OP.i32(0)),
        OP.set(uLen, OP.i32(1)),
        OP.set(tmpA, chgD_get(OP.i32(0))),
        OP.set(tmpB, chgI_get(OP.i32(0))),
        OP.set(i, OP.i32(1)),
        OP.block(VOID, [
          OP.loop(VOID, [
            OP.br_if(1, OP.ge_u(OP.get(i), OP.get(chgCount))),
            OP.set(tmpA, OP.add(OP.get(tmpA), chgD_get(OP.get(i)))),
            OP.set(tmpB, OP.add(OP.get(tmpB), chgI_get(OP.get(i)))),
            OP.set(cur, hunkE_get(OP.sub(OP.get(uLen), OP.i32(1)))),
            OP.if_(VOID, OP.le_s(OP.sub(chgO_get(OP.get(i)), OP.add(chgO_get(OP.get(cur)), chgD_get(OP.get(cur)))), OP.i32(6)), [
              hunkE_set(OP.sub(OP.get(uLen), OP.i32(1)), OP.get(i)),
            ], [
              hunkS_set(OP.get(uLen), OP.get(i)),
              hunkE_set(OP.get(uLen), OP.get(i)),
              OP.set(uLen, OP.add(OP.get(uLen), OP.i32(1))),
            ]),
            OP.set(i, OP.add(OP.get(i), OP.i32(1))),
            OP.br(0),
          ]),
        ]),
      ]),

      OP.set(len1, OP.sub(offA_at(OP.get(nFull)), offA_at(OP.i32(0)))),
      OP.set(len2, OP.sub(offB_at(OP.get(mFull)), offB_at(OP.i32(0)))),
      OP.call(1, OP.add(
        OP.get(outPos),
        OP.add(
          OP.add(OP.get(len1), OP.get(len2)),
          OP.shl(OP.add(OP.add(OP.get(uLen), OP.add(OP.get(tmpA), OP.get(tmpB))), OP.i32(8)), OP.i32(6))
        )
      )),

      OP.v128Store(OP.get(outPos), OP.v128Load(OP.i32(HDR_P1_OFF))),
      OP.store32(OP.add(OP.get(outPos), OP.i32(16)), OP.load32(OP.i32(HDR_P1_OFF + 16), 0, 0), 0, 0),
      OP.set(outPos, OP.call(0, OP.add(OP.get(outPos), OP.i32(19)), OP.get(nFull))),

      OP.store64u(OP.get(outPos), OP.load64u(OP.i32(HDR_P2_OFF))),
      OP.set(outPos, OP.call(0, OP.add(OP.get(outPos), OP.i32(5)), OP.get(mFull))),

      OP.store64u(OP.get(outPos), OP.load64u(OP.i32(HDR_P3_OFF))),
      OP.set(outPos, OP.call(0, OP.add(OP.get(outPos), OP.i32(7)), OP.get(uLen))),

      OP.store64u(OP.get(outPos), OP.load64u(OP.i32(HDR_P4_OFF))),
      OP.store8(OP.add(OP.get(outPos), OP.i32(8)), OP.load8u(OP.i32(HDR_P4_OFF + 8))),
      OP.set(outPos, OP.call(0, OP.add(OP.get(outPos), OP.i32(9)), OP.get(tmpA))),

      OP.store64u(OP.get(outPos), OP.load64u(OP.i32(HDR_P5_OFF))),
      OP.store16(OP.add(OP.get(outPos), OP.i32(8)), OP.load16u(OP.i32(HDR_P5_OFF + 8), 0, 0), 0, 0),
      OP.set(outPos, OP.call(0, OP.add(OP.get(outPos), OP.i32(10)), OP.get(tmpB))),
      emitNL(),

      OP.set(h, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.br_if(1, OP.ge_u(OP.get(h), OP.get(uLen))),
          OP.set(lo, hunkS_get(OP.get(h))),
          OP.set(hi, hunkE_get(OP.get(h))),
          OP.set(ax, OP.sub(chgO_get(OP.get(lo)), OP.i32(3))),
          OP.if_(VOID, OP.lt_s(OP.get(ax), OP.i32(0)), [OP.set(ax, OP.i32(0))]),
          OP.set(ay, OP.sub(chgP_get(OP.get(lo)), OP.sub(chgO_get(OP.get(lo)), OP.get(ax)))),
          OP.set(cur, OP.sub(OP.get(nFull), OP.add(chgO_get(OP.get(hi)), chgD_get(OP.get(hi))))),
          OP.if_(VOID, OP.gt_s(OP.get(cur), OP.i32(3)), [OP.set(cur, OP.i32(3))]),
          OP.set(nx, OP.add(OP.add(chgO_get(OP.get(hi)), chgD_get(OP.get(hi))), OP.get(cur))),
          OP.set(ny, OP.add(OP.add(chgP_get(OP.get(hi)), chgI_get(OP.get(hi))), OP.get(cur))),

          OP.store16(OP.get(outPos), OP.i32(0x2040), 0, 0),
          OP.set(outPos, OP.call(0, OP.add(OP.get(outPos), OP.i32(2)), OP.add(OP.get(ax), OP.i32(1)))),
          OP.store8(OP.get(outPos), OP.i32(0x20)),
          OP.set(outPos, OP.call(0, OP.add(OP.get(outPos), OP.i32(1)), OP.sub(OP.get(nx), OP.get(ax)))),
          OP.store8(OP.get(outPos), OP.i32(0x20)),
          OP.set(outPos, OP.call(0, OP.add(OP.get(outPos), OP.i32(1)), OP.add(OP.get(ay), OP.i32(1)))),
          OP.store8(OP.get(outPos), OP.i32(0x20)),
          OP.set(outPos, OP.call(0, OP.add(OP.get(outPos), OP.i32(1)), OP.sub(OP.get(ny), OP.get(ay)))),
          emitNL(),

          OP.set(cur, OP.get(ax)),
          OP.set(i, OP.get(lo)),
          OP.block(VOID, [
            OP.loop(VOID, [
              OP.br_if(1, OP.gt_u(OP.get(i), OP.get(hi))),
              OP.set(slot, chgO_get(OP.get(i))),
              OP.set(tag, chgP_get(OP.get(i))),
              OP.set(tmpA, chgD_get(OP.get(i))),
              OP.set(tmpB, chgI_get(OP.get(i))),

              OP.block(VOID, [
                OP.loop(VOID, [
                  OP.br_if(1, OP.ge_u(OP.get(cur), OP.get(slot))),
                  OP.store8(OP.get(outPos), OP.i32(0x3d)),
                  OP.set(outPos, OP.add(OP.get(outPos), OP.i32(1))),
                  OP.set(p1, offA_at(OP.get(cur))),
                  OP.set(len1, OP.sub(offA_at(OP.add(OP.get(cur), OP.i32(1))), OP.get(p1))),
                  ...emitSlice(),
                  OP.if_(VOID, OP.and(OP.get(oldBare), OP.eq(OP.add(OP.get(cur), OP.i32(1)), OP.get(nFull))), [emitBare()]),
                  OP.set(cur, OP.add(OP.get(cur), OP.i32(1))),
                  OP.br(0),
                ]),
              ]),

              OP.set(j, OP.i32(0)),
              OP.block(VOID, [
                OP.loop(VOID, [
                  OP.br_if(1, OP.ge_u(OP.get(j), OP.get(tmpA))),
                  OP.store8(OP.get(outPos), OP.i32(0x2d)),
                  OP.set(outPos, OP.add(OP.get(outPos), OP.i32(1))),
                  OP.set(candIdx, OP.add(OP.get(slot), OP.get(j))),
                  OP.set(p1, offA_at(OP.get(candIdx))),
                  OP.set(len1, OP.sub(offA_at(OP.add(OP.get(candIdx), OP.i32(1))), OP.get(p1))),
                  ...emitSlice(),
                  OP.if_(VOID, OP.and(OP.get(oldBare), OP.eq(OP.add(OP.get(candIdx), OP.i32(1)), OP.get(nFull))), [emitBare()]),
                  OP.set(j, OP.add(OP.get(j), OP.i32(1))),
                  OP.br(0),
                ]),
              ]),

              OP.set(j, OP.i32(0)),
              OP.block(VOID, [
                OP.loop(VOID, [
                  OP.br_if(1, OP.ge_u(OP.get(j), OP.get(tmpB))),
                  OP.store8(OP.get(outPos), OP.i32(0x2b)),
                  OP.set(outPos, OP.add(OP.get(outPos), OP.i32(1))),
                  OP.set(candIdx, OP.add(OP.get(tag), OP.get(j))),
                  OP.set(p1, offB_at(OP.get(candIdx))),
                  OP.set(len1, OP.sub(offB_at(OP.add(OP.get(candIdx), OP.i32(1))), OP.get(p1))),
                  ...emitSlice(),
                  OP.if_(VOID, OP.and(OP.get(newBare), OP.eq(OP.add(OP.get(candIdx), OP.i32(1)), OP.get(mFull))), [emitBare()]),
                  OP.set(j, OP.add(OP.get(j), OP.i32(1))),
                  OP.br(0),
                ]),
              ]),

              OP.set(cur, OP.add(OP.get(slot), OP.get(tmpA))),
              OP.set(i, OP.add(OP.get(i), OP.i32(1))),
              OP.br(0),
            ]),
          ]),

          OP.block(VOID, [
            OP.loop(VOID, [
              OP.br_if(1, OP.ge_u(OP.get(cur), OP.get(nx))),
              OP.store8(OP.get(outPos), OP.i32(0x3d)),
              OP.set(outPos, OP.add(OP.get(outPos), OP.i32(1))),
              OP.set(p1, offA_at(OP.get(cur))),
              OP.set(len1, OP.sub(offA_at(OP.add(OP.get(cur), OP.i32(1))), OP.get(p1))),
              ...emitSlice(),
              OP.if_(VOID, OP.and(OP.get(oldBare), OP.eq(OP.add(OP.get(cur), OP.i32(1)), OP.get(nFull))), [emitBare()]),
              OP.set(cur, OP.add(OP.get(cur), OP.i32(1))),
              OP.br(0),
            ]),
          ]),

          OP.set(h, OP.add(OP.get(h), OP.i32(1))),
          OP.br(0),
        ]),
      ]),

      OP.ret(OP.get(outPos)),
    ];
  });
  f.results = [I32];
  funcs.push(f);
}

// Func 6: processCasesJson(inPtr, inLen, outPtr) -> i32
{
  const f = makeFunc([I32, I32, I32], [I32, I32, I32, I32, I32, I32, I32], ([pos, end, outPos, b, caseIdx, hasInput, flags]) => {
    const [inPtr, inLen, outPtr] = [0, 1, 2];

    const skipWs = () => OP.block(VOID, [
      OP.loop(VOID, [
        OP.br_if(1, OP.ge_u(OP.get(pos), OP.get(end))),
        OP.set(b, OP.load8u(OP.get(pos))),
        OP.br_if(1, OP.and(
          OP.and(OP.ne(OP.get(b), OP.i32(0x20)), OP.ne(OP.get(b), OP.i32(0x0a))),
          OP.and(OP.ne(OP.get(b), OP.i32(0x0d)), OP.ne(OP.get(b), OP.i32(0x09)))
        )),
        OP.set(pos, OP.add(OP.get(pos), OP.i32(1))),
        OP.br(0),
      ]),
    ]);

    const expectChar = (ch) => [
      skipWs(),
      OP.if_(VOID, OP.or(OP.ge_u(OP.get(pos), OP.get(end)), OP.ne(OP.load8u(OP.get(pos)), OP.i32(ch))), [OP.ret(OP.i32(-1))]),
      OP.set(pos, OP.add(OP.get(pos), OP.i32(1))),
    ];

    return [
      OP.set(pos, OP.get(inPtr)),
      OP.set(end, OP.add(OP.get(inPtr), OP.get(inLen))),
      OP.call(1, OP.add(OP.get(outPtr), OP.i32(4096))),
      OP.store64u(OP.get(end), OP.i64(0n), 0),
      OP.store64u(OP.get(end), OP.i64(0n), 8),
      OP.store64u(OP.get(end), OP.i64(0n), 16),
      OP.store64u(OP.get(end), OP.i64(0n), 24),

      OP.set(outPos, OP.get(outPtr)),
      ...expectChar(0x5b),
      OP.store8(OP.get(outPos), OP.i32(0x5b)),
      OP.set(outPos, OP.add(OP.get(outPos), OP.i32(1))),

      skipWs(),
      OP.if_(VOID, OP.ge_u(OP.get(pos), OP.get(end)), [OP.ret(OP.i32(-1))]),
      OP.if_(VOID, OP.eq(OP.load8u(OP.get(pos)), OP.i32(0x5d)), [
        OP.set(pos, OP.add(OP.get(pos), OP.i32(1))),
        skipWs(),
        OP.if_(VOID, OP.ne(OP.get(pos), OP.get(end)), [OP.ret(OP.i32(-1))]),
        OP.store8(OP.get(outPos), OP.i32(0x5d)),
        OP.ret(OP.i32(2)),
      ]),

      OP.set(caseIdx, OP.i32(0)),
      OP.block(VOID, [
        OP.loop(VOID, [
          OP.if_(VOID, OP.gt_u(OP.get(caseIdx), OP.i32(0)), [
            ...expectChar(0x2c),
            OP.call(1, OP.add(OP.get(outPos), OP.i32(64))),
            OP.store8(OP.get(outPos), OP.i32(0x2c)),
            OP.set(outPos, OP.add(OP.get(outPos), OP.i32(1))),
          ]),
          ...expectChar(0x7b),
          OP.set(hasInput, OP.i32(0)),

          OP.block(VOID, [
            OP.loop(VOID, [
              ...expectChar(0x22),
              OP.if_(VOID, OP.gt_u(OP.add(OP.get(pos), OP.i32(3)), OP.get(end)), [OP.ret(OP.i32(-1))]),
              OP.if_(VOID, OP.and(
                OP.eq(OP.load16u(OP.get(pos), 0, 0), OP.i32(0x6469)),
                OP.eq(OP.load8u(OP.get(pos), 2), OP.i32(0x22))
              ), [
                OP.set(pos, OP.add(OP.get(pos), OP.i32(3))),
                ...expectChar(0x3a),
                ...expectChar(0x22),
                OP.block(VOID, [
                  OP.loop(VOID, [
                    OP.if_(VOID, OP.ge_u(OP.get(pos), OP.get(end)), [OP.ret(OP.i32(-1))]),
                    OP.set(b, OP.load8u(OP.get(pos))),
                    OP.if_(VOID, OP.eq(OP.get(b), OP.i32(0x22)), [
                      OP.set(pos, OP.add(OP.get(pos), OP.i32(1))),
                      OP.br(2),
                    ]),
                    OP.set(pos, OP.add(OP.get(pos), OP.select(OP.i32(2), OP.i32(1), OP.eq(OP.get(b), OP.i32(0x5c))))),
                    OP.br(0),
                  ]),
                ]),
              ], [
                OP.if_(VOID, OP.gt_u(OP.add(OP.get(pos), OP.i32(6)), OP.get(end)), [OP.ret(OP.i32(-1))]),
                OP.if_(VOID, OP.and(
                  OP.eq(OP.load32(OP.get(pos), 0, 0), OP.i32(0x75706e69)),
                  OP.eq(OP.load16u(OP.get(pos), 4, 0), OP.i32(0x2274))
                ), [
                  OP.set(pos, OP.add(OP.get(pos), OP.i32(6))),
                  ...expectChar(0x3a),
                  ...expectChar(0x7b),
                  OP.set(flags, OP.i32(0)),
                  OP.block(VOID, [
                    OP.loop(VOID, [
                      ...expectChar(0x22),
                      OP.if_(VOID, OP.gt_u(OP.add(OP.get(pos), OP.i32(4)), OP.get(end)), [OP.ret(OP.i32(-1))]),
                      OP.set(b, OP.load32(OP.get(pos), 0, 0)),
                      OP.if_(VOID, OP.eq(OP.get(b), OP.i32(0x22646c6f)), [
                        OP.set(pos, OP.add(OP.get(pos), OP.i32(4))),
                        ...expectChar(0x3a),
                        ...expectChar(0x22),
                        OP.set(pos, OP.call(2, OP.get(pos), OP.get(end), OP.i32(OFF_A), OP.i32(ST_NFULL))),
                        OP.if_(VOID, OP.lt_s(OP.get(pos), OP.i32(0)), [OP.ret(OP.get(pos))]),
                        OP.set(flags, OP.or(OP.get(flags), OP.i32(1))),
                      ], [
                        OP.if_(VOID, OP.eq(OP.get(b), OP.i32(0x2277656e)), [
                          OP.set(pos, OP.add(OP.get(pos), OP.i32(4))),
                          ...expectChar(0x3a),
                          ...expectChar(0x22),
                          OP.set(pos, OP.call(2, OP.get(pos), OP.get(end), OP.i32(OFF_B), OP.i32(ST_MFULL))),
                          OP.if_(VOID, OP.lt_s(OP.get(pos), OP.i32(0)), [OP.ret(OP.get(pos))]),
                          OP.set(flags, OP.or(OP.get(flags), OP.i32(2))),
                        ], [
                          OP.ret(OP.i32(-1)),
                        ]),
                      ]),
                      skipWs(),
                      OP.if_(VOID, OP.ge_u(OP.get(pos), OP.get(end)), [OP.ret(OP.i32(-1))]),
                      OP.set(b, OP.load8u(OP.get(pos))),
                      OP.set(pos, OP.add(OP.get(pos), OP.i32(1))),
                      OP.br_if(0, OP.eq(OP.get(b), OP.i32(0x2c))),
                      OP.if_(VOID, OP.ne(OP.get(b), OP.i32(0x7d)), [OP.ret(OP.i32(-1))]),
                      OP.br(1),
                    ]),
                  ]),
                  OP.if_(VOID, OP.ne(OP.get(flags), OP.i32(3)), [OP.ret(OP.i32(-1))]),
                  OP.set(hasInput, OP.i32(1)),
                ], [
                  OP.ret(OP.i32(-1)),
                ]),
              ]),
              skipWs(),
              OP.if_(VOID, OP.ge_u(OP.get(pos), OP.get(end)), [OP.ret(OP.i32(-1))]),
              OP.set(b, OP.load8u(OP.get(pos))),
              OP.set(pos, OP.add(OP.get(pos), OP.i32(1))),
              OP.br_if(0, OP.eq(OP.get(b), OP.i32(0x2c))),
              OP.if_(VOID, OP.ne(OP.get(b), OP.i32(0x7d)), [OP.ret(OP.i32(-1))]),
              OP.br(1),
            ]),
          ]),
          OP.if_(VOID, OP.eqz(OP.get(hasInput)), [OP.ret(OP.i32(-1))]),

          OP.call(1, OP.add(OP.get(outPos), OP.i32(64))),
          OP.store8(OP.get(outPos), OP.i32(0x22)),
          OP.set(outPos, OP.call(5, OP.add(OP.get(outPos), OP.i32(1)), OP.i32(1))),
          OP.if_(VOID, OP.lt_s(OP.get(outPos), OP.i32(0)), [OP.ret(OP.get(outPos))]),
          OP.store8(OP.get(outPos), OP.i32(0x22)),
          OP.set(outPos, OP.add(OP.get(outPos), OP.i32(1))),

          OP.set(caseIdx, OP.add(OP.get(caseIdx), OP.i32(1))),
          skipWs(),
          OP.if_(VOID, OP.ge_u(OP.get(pos), OP.get(end)), [OP.ret(OP.i32(-1))]),
          OP.br_if(1, OP.eq(OP.load8u(OP.get(pos)), OP.i32(0x5d))),
          OP.br(0),
        ]),
      ]),

      OP.set(pos, OP.add(OP.get(pos), OP.i32(1))),
      skipWs(),
      OP.if_(VOID, OP.ne(OP.get(pos), OP.get(end)), [OP.ret(OP.i32(-1))]),
      OP.store8(OP.get(outPos), OP.i32(0x5d)),
      OP.set(outPos, OP.add(OP.get(outPos), OP.i32(1))),
      OP.ret(OP.sub(OP.get(outPos), OP.get(outPtr))),
    ];
  });
  f.results = [I32];
  funcs.push(f);
}

// Func 7: diffRawUtf8(oldPtr, oldLen, newPtr, newLen, outPtr) -> i32
{
  const f = makeFunc([I32, I32, I32, I32, I32], [I32], ([res]) => {
    const [oldPtr, oldLen, newPtr, newLen, outPtr] = [0, 1, 2, 3, 4];
    return [
      OP.set(res, OP.call(3, OP.get(oldPtr), OP.get(oldLen), OP.i32(OFF_A), OP.i32(ST_NFULL))),
      OP.if_(VOID, OP.lt_s(OP.get(res), OP.i32(0)), [OP.ret(OP.get(res))]),
      OP.set(res, OP.call(3, OP.get(newPtr), OP.get(newLen), OP.i32(OFF_B), OP.i32(ST_MFULL))),
      OP.if_(VOID, OP.lt_s(OP.get(res), OP.i32(0)), [OP.ret(OP.get(res))]),
      OP.set(res, OP.call(5, OP.get(outPtr), OP.i32(0))),
      OP.if_(VOID, OP.lt_s(OP.get(res), OP.i32(0)), [OP.ret(OP.get(res))]),
      OP.ret(OP.sub(OP.get(res), OP.get(outPtr))),
    ];
  });
  f.results = [I32];
  funcs.push(f);
}

const typeEntries = funcs.map((fn) => [
  0x60,
  ...uleb(fn.params.length),
  ...fn.params,
  ...uleb(fn.results.length),
  ...fn.results,
]);
const typeSec = section(1, [...uleb(typeEntries.length), ...typeEntries.flat()]);
const funcSec = section(3, [...uleb(funcs.length), ...funcs.map((_, i) => uleb(i)).flat()]);
const memSec = section(5, [1, 0x00, ...uleb(INITIAL_PAGES)]);
const exportsList = [
  [...strBytes('memory'), 0x02, 0x00],
  [...strBytes('processCasesJson'), 0x00, ...uleb(6)],
  [...strBytes('diffRawUtf8'), 0x00, ...uleb(7)],
];
const exportSec = section(7, [...uleb(exportsList.length), ...exportsList.flat()]);
const codeSec = section(10, [...uleb(funcs.length), ...funcs.flatMap((fn) => fn.body)]);

const dataPayload = Buffer.alloc(250);
for (let n = 0; n < 100; n++) {
  dataPayload[2 * n] = 48 + Math.floor(n / 10);
  dataPayload[2 * n + 1] = 48 + (n % 10);
}
dataPayload.write('makefun-diff/1 old=', 200, 'utf8');
dataPayload.write(' new=', 219, 'utf8');
dataPayload.write(' hunks=', 224, 'utf8');
dataPayload.write(' deleted=', 231, 'utf8');
dataPayload.write(' inserted=', 240, 'utf8');

const dataSec = section(11, [
  1,
  0x00,
  0x41, ...sleb(DEC2_PTR), 0x0b,
  ...uleb(dataPayload.length),
  ...dataPayload,
]);

const wasmBytes = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d,
  0x01, 0x00, 0x00, 0x00,
  ...typeSec,
  ...funcSec,
  ...memSec,
  ...exportSec,
  ...codeSec,
  ...dataSec,
]);

const mod = new WebAssembly.Module(wasmBytes);
const inst = new WebAssembly.Instance(mod);
if (typeof inst.exports.processCasesJson !== 'function') throw new Error('Missing export');

const outDir = dirname(fileURLToPath(import.meta.url));
const outPath = join(outDir, 'engine.wasm');
writeFileSync(outPath, wasmBytes);
console.log(`Built engine.wasm: ${wasmBytes.byteLength} bytes, IN_OFFSET=${IN_OFFSET} (${IN_OFFSET >>> 16} pages), INITIAL_PAGES=${INITIAL_PAGES}`);
