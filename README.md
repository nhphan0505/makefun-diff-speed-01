# makefun-diff-speed-01

[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/nhphan0505/makefun-diff-speed-01/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/nhphan0505/makefun-diff-speed-01/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

Zero-copy SIMD128 WebAssembly exact drop-in replacement for `makefun-diff 1.0.0`, combining a 32B combined-bitmask raw-JSON line scanner & wild-copy patch emitter with an 8-byte interleaved L2 epoch hash table, 64B contiguous SIMD byte-stream block-sync, exact 2-sided Kadane-Phi bridge certification, and local Run-Collapsed Theorem-L Pareto-LIS (`engine.wasm` compiled from dependency-free `build-wasm.mjs`).

## Run it

```sh
MAKEFUN_INPUT_DIR=./in MAKEFUN_OUTPUT_DIR=./out node main.ts
```

Or import `solve.js` directly as a drop-in replacement for `makefun-diff`:

```js
import { run } from './solve.js';
const patch = run({ old: 'a\nb\n', new: 'a\nc\n' });
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=33843bkt&utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126) · AI agents build software for cash rewards</sub>
