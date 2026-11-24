# A RUNPATH operand and a symbol map on the same pipe

A package exports `old_api` returning 73. The request sets RUNPATH from `@/dev/stdin` and renames symbols from `/dev/stdin`. Both arguments identify the same kernel pipe. Upstream opens a response source and reads the count reported by stat. On this pipe the count is zero, so the map still reads `old_api new_api`. The map takes lines through the first blank line or EOF. This explains why reversing the two options leaves both requested results intact. [Upstream response reader](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L187-L215) · [Upstream map parser](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3240-L3266)

| Editor and ordinary request | Fresh RUNPATH with the response first | Fresh dynamic lookup with the response first | With the map first |
|---|---|---|---|
| Upstream `2b4b49d36` | Empty | Only `new_api` returns 73 | Same two observations |
| Lean `893699da6` | The entire map including newline | Only `old_api` returns 73 | Empty RUNPATH and `new_api` returns 73 |
| Lean `78b0b97fa` | Empty | Only `new_api` returns 73 | Same two observations |

With the old-section flag, the earlier editor also refused the map-first request and preserved the existing destination. Both orders succeed on the joined editor and upstream. Adding the print flag printed the original RUNPATH and yielded exactly the same file as the corresponding bare request. Each lookup opened the emitted library in a new process. [Native output and file hashes](results.txt) · [Reproducer](check.py)

Keeping the writer open after the terminating blank line distinguishes a further obligation. Upstream published the renamed library while the writer remained open. Both Lean editors drained the bytes and blocked inside a kernel pipe read. Closing the writer let each finish with the correct symbol. The check observes available bytes in the pipe and wait channels of the editor's threads.

Run `python3 check.py UPSTREAM_PATH PREVIOUS_LEAN_PATH JOINED_LEAN_PATH` on Linux with cc and glibc. The tested native SHA-256 values in that order were `e8978f5b6a0ac333c04b5e4c7a0d06ed6c5cb98438014ae63195ecd950f26168`, `c6b73ae407e7af7e0b5e48e46ae085f846f1fb4bfb60b65a7a06cbd8a3ccf1b3` and `c0cd89c792a3bcf487f6bdab3e6fd0c58be0b665003da4a8d60d67095d7d604a`. The upstream executable came from a fresh bootstrap and configured build of the pinned revision.
