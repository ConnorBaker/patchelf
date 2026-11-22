# An ordinary SONAME edit bypasses the activation-aware object check

On the same 2,049-byte AArch64 ET_DYN file used in the page-tail experiment, the 3e473 candidate successfully publishes a changed SONAME and changes Linux main execution from 53 to 0. In a separate process glibc reads the exported one-byte `sampled` object as zero before and after. Upstream publishes the requested SONAME and preserves both original readings. The candidate’s new activation-aware object reader detects the loss when called separately. [Complete hashes and 12 native commands](results.json) · [Original ELF layout and two loading contexts](../typed/README.md)

| SONAME request | Candidate main / opened | Upstream main / opened |
|---|---:|---:|
| Original `libsample.so` | 53 / 0 | 53 / 0 |
| `x` | 0 / 0 | 53 / 0 |
| `sampled` (already present as an exported symbol name) | 0 / 0 | 53 / 0 |
| `libwith-a-long-new-provider-name.so` | 0 / 0 | 53 / 0 |

All files validate under the candidate, and all three editors print exactly the requested SONAME. Every selected output is byte-identical to its 7a3 predecessor for the same request. Identity produces the original bytes. The long request extends the original RX LOAD from file/memory sizes 0x288/0x801 to 0x1050/0x1050. At the symbol address 0x400800 the issued image now has a backed zero. Upstream keeps the original LOAD and adds a separate RW LOAD at 0x410000. [ELF generator and subprocess measurements](replay.py)

## The reached caller

In product `3e473afcfd361dc43eea17ae489b2db0a63924bc`, `flagFile` sees little-endian ELF64 as non-foreign. The class-specific SONAME arm is guarded by `foreign`, and `classFlags` excludes the value key `--set-soname`. The remaining ordinary call is `ordinaryPathBody … false`. Its `flagRunActions` compares the last original SONAME with the request. For a difference it appends the operand to the dynamic string pool and calls `putDynamicRow` with the new pool. That call uses `encodeEditWith`; the byte-local tag-only branch requires an absent pool argument. Even a one-byte new SONAME and an already-stored spelling take this encode route.

The resulting buffer goes to `pathBytes`, then `flagBytes` and ordinary publication. The `initialObjectsAt` and `retainObjectValues` calls in `flagBytes` are nested in the registered `--set-rpath` branch. Standalone SONAME supplies no such request. On the actual captured outputs, the probe ran the production functions with the same input and request. [Probe](Check.lean)

| Output presented for the long request | Equals ordinary generator output | Publication check accepts presented output | Separate activation-aware retention check |
|---|---|---|---|
| Candidate `d0457626…` | yes | yes | `initial object data changed` |
| Upstream `cc6bada5…` | no | yes | passes |

The same original with an unchanged request passed all three comparisons. Standalone SONAME therefore has a reachable failing placement and a separately witnessed feasible placement. A guard alone could prevent this publication; admitting a changed request still requires a placement that preserves the object in both contexts. This experiment tested this SONAME route only.

Run the native comparison with the prebuilt binaries on AArch64 Linux with a 4 KiB page and GNU as/ld. Their complete SHA-256 values are checked. With `--sdk` and `--lib`, the same runner also replays the production generator, publication selection and source/output object reads on the frozen 3e473 Flags interfaces.

```sh
python3 -B replay.py --old /path/to/7a3/native --candidate /path/to/3e473/native --upstream /path/to/upstream/native
```
