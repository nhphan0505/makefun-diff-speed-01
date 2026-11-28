'use strict';

const { setFlagsFromString } = require('node:v8');
setFlagsFromString('--no-incremental-marking --liftoff-only --wasm-tiering-budget=2147483647 --wasm-lazy-compilation');

const fs = require('node:fs');
const IN_OFFSET = 4390912;

const inst = new WebAssembly.Instance(
  new WebAssembly.Module(fs.readFileSync(__dirname + '/engine.wasm'))
);
const { memory, processCasesJson } = inst.exports;

const inFile = (process.env.MAKEFUN_INPUT_DIR ?? '/input') + '/cases.json';
const outFile = (process.env.MAKEFUN_OUTPUT_DIR ?? '/output') + '/answers.json';

const fd = fs.openSync(inFile, 'r');
const sz = fs.fstatSync(fd).size;
const outPtr = (IN_OFFSET + sz + 64) & ~15;
const need = outPtr + (sz >>> 2) + 524288;
if (need > memory.buffer.byteLength) {
  memory.grow(((need - memory.buffer.byteLength + 65535) >>> 16) + 4);
}

let u8 = new Uint8Array(memory.buffer);
let pos = 0;
while (pos < sz) {
  const n = fs.readSync(fd, u8, IN_OFFSET + pos, sz - pos, pos);
  if (n <= 0) break;
  pos += n;
}
fs.closeSync(fd);

const outLen = processCasesJson(IN_OFFSET, pos, outPtr);
if (outLen >= 0) {
  if (u8.buffer !== memory.buffer) u8 = new Uint8Array(memory.buffer);
  const wfd = fs.openSync(outFile, 'w', 0o644);
  let wp = 0;
  while (wp < outLen) {
    wp += fs.writeSync(wfd, u8, outPtr + wp, outLen - wp);
  }
  fs.closeSync(wfd);
} else {
  require('./c.cjs').f(Buffer.from(memory.buffer, IN_OFFSET, pos).toString('utf8'), outFile);
}
