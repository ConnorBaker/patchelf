# Which header-layout options can the editor already honor?

The selected change accepts `--no-sort` by continuing with precisely the same command. The writer already copies the original program-header sequence and inserts a new LOAD at its address-ordered cut when one is needed. A resolution-cache addition copies the section directory then appends its new row. Removal keeps original ordinals for the surviving sections. There is no sorting step to turn off. The option adds one physical line to the command and changes one existing help line. The 17 production Lean modules reachable from Main grow from 3,268 to 3,269 lines. The C output primitive adds 66 lines on both sides, for 3,334 and 3,335 respectively. [Changed command](no-sort.patch) · [LOAD insertion](../../../editor/Editor/Dynamic.lean) · [Section addition/removal](../../../editor/Editor/ResolutionNote.lean) · [Upstream option contract](https://github.com/NixOS/patchelf/blob/2b4b49d36/patchelf.1#L116-L119)

Four lines of Lean prove equality of the complete public IO action for an initial modifier followed by any nonempty argument list, by definitional equality. The result includes errors, print effects, multi-file edits and writes. It speaks about this Lean action. Header ordering on actual C++ and Lean outputs has a separate executable test. The empty tail takes the CLI’s no-arguments usage branch when the modifier is absent. [Proof](NoSort.lean) · [Maintained test](../../../editor/tests/comparison.py)

## What a running package sees

The replay builds a DSO, a linked client with an origin-relative search path, and a second DSO input that exchanges only the NOTE and STACK program-header positions. A call to the installed library returns 73. The client also calls glibc’s `dl_iterate_phdr` and checks the loaded header order against the output file. A long SET requires another LOAD on both implementations. A shorter SET exercises Lean’s original seven-row result on this host. Each command prints the original path and each edited file prints its new path. [Reproducer](replay.py) · [glibc iteration](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-iteratephdr.c)

| On the long SET, on either input | Original | Upstream ordinary | Upstream with no-sort | Lean ordinary / with no-sort |
|---|---:|---:|---:|---:|
| Section index of .dynstr | 5 | 30 | 5 | 5 / 5 |
| Number of LOADs | 2 | 3 | 3 | 3 / 3 |
| Provider return | 73 | 73 | 73 | 73 / 73 |
| Original program-header order survives | yes | no | yes | yes / yes |

All eight C++ combinations of sorting, clobbering and diagnostics ran on both inputs. Disabling sorting preserves the source section-name order here. Disabling clobbering independently retains the original 19-byte symbol spelling at its old physical address. Ordinary C++ fills that range with 19 Zs. Enabling debug gives nonempty edit diagnostics on stderr and preserves the entire edited file. Setting `PATCHELF_DEBUG` to either an empty string or `0` also enables those diagnostics. The compact pre-change executable rejects all three spellings and preserves a pre-existing destination. A pure upstream print-rpath on the same source emits no debug lines, so that single query cannot establish diagnostic support. [Reference writer](https://github.com/NixOS/patchelf/blob/2b4b49d36/src/patchelf.cc#L710-L730) · [Environment selection](https://github.com/NixOS/patchelf/blob/2b4b49d36/src/patchelf.cc#L3118-L3122) · [Replay](replay.py)

Exact C++ layout depends on the allocation path. In particular, when an ET_EXEC section-header table would be overwritten early, upstream can sort the sections during its intermediate move even with the flag on. The measured contract here is the user-facing suppression of optional header sorting. It permits a writer to add necessary rows. The reference and selected Lean writers choose different placements. [Upstream intermediate move](https://github.com/NixOS/patchelf/blob/2b4b49d36/src/patchelf.cc#L1125-L1143) · [Upstream final switches](https://github.com/NixOS/patchelf/blob/2b4b49d36/src/patchelf.cc#L1355-L1378)

The prior whole-file inventory was rerun on ce4c81d58. On long → longer, Lean returns four `strings` lines containing the shared symbol name and one with eight Xs. Upstream’s no-clobber yields five and two. These counts distinguish the physical constructions even when each file still exports the symbol. Upstream’s guard around Z-filling is separate from its targeted old-RPATH handling. A blanket identity interpretation of debug would lose the actual edit diagnostics. The packet selects only no-sort. [Shared original and byte-level replay](../shared-path-inventory/README.md)

## Reproduce

Use a GNU/Linux ELF toolchain with GNU ld, the two original editors and the selected candidate. The observed binaries were C++ 2b4b49d36 (`48efde6a…`), Lean ce4c81d58 (`51556601…`) and Lean 1c88b14c7 (`8570432d…`). The patch applies at ce4c81d58; 1c88b14c7 includes it. The private AOT build and standalone proof used the editor’s pinned Lean 4.36.0-rc2. The research replay compiles its two inputs and client in a temporary directory and removes them. The normal comparison harness also exercises a second installed provider returning 17 and reopens the output through its own ELF roles.

```sh
cd editor
lake build patchelf
lake env lean ../research/compact-editor/layout-options/NoSort.lean
python3 -B ../research/compact-editor/layout-options/replay.py \
  /path/to/pinned-cpp /path/to/ce4c81d58 .lake/build/bin/patchelf
```
