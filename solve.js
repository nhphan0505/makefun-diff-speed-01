import { createRequire } from 'node:module';

const { r } = createRequire(import.meta.url)('./c.cjs');

export function run(input) {
  return r(input);
}
