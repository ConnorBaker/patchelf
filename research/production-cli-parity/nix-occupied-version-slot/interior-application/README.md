# An executable that reads its own application data

The AArch64 guest opens its own executable and reports the number and position of occurrences of the requested byte string. It exits zero for exactly one occurrence at the requested offset, two for a unique occurrence elsewhere and three when the count differs from one. Both original executables exit zero. Neither has an EOF trailer. The marked bytes lie in the same gap between original ELF-owned ranges. [Guest](application.c) · [Range discovery and command replay](replay.py)

| Growing SET with a 205-byte request | Key originally at 3,612 | Key originally at 34,178 |
| --- | --- | --- |
| 1b ordinary | Missing | Missing |
| 1b print and SET | One copy at 70,800 | One copy at 101,366 |
| Pinned upstream, either command | One copy at 3,612 | One copy at 34,178 |

All eight growing outputs report the requested path. Shortening the path preserves both original offsets in all eight paired controls. For the interior key at 34,178, restoring its exact bytes over zeros in the ordinary output makes the guest exit zero. For the key at 3,612 the same experiment corrupts a required dynamic symbol name. The guest fails during dynamic linking with exit 127 even though reading the requested path still succeeds. Upstream's actual output witnesses a feasible different placement on this source. [Start of gap](1b-start.json) · [Middle of gap](1b-middle.json)

The observations distinguish a file-offset application reader, a scanner that requires one intact occurrence, and an ELF reader that resolves a symbol through the moved pool. Preserving one whole interval at a fresh offset satisfies the scanner here. If the caller elects a fixed origin and the new symbol pool requires different bytes there, the writer must choose another placement or refuse that candidate. An arbitrary hole has no application-specific interpretation declared by ELF. This control supplies one explicitly through the running guest.
