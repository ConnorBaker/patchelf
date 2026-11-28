# What does a package-wide dynamic-symbol rename require?

The official test generates 2,000 exported functions and a requester that calls each one. Its first map also renames four weak undefined symbols in the library, then reverses all 2,004 names. The test compares sorted dynamic names and ordered relocation-name columns through both edits. A second map renames only the 2,000 definitions, in both original files. The relocated requester must start with immediate binding and call them all. Finally a nonexistent map entry must permit a simultaneous path SET on the original library. [Pinned test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/rename-dynamic-symbols.sh) · [Pinned fixture rules](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/Makefile.am#L250-L269)

| Ordinary AArch64 command | Exit | First or final observation |
|---|---:|---|
| Selected Lean, `5e0f56db314bcde9432802e432017b6d2e907da02e63a43b4fb5480ee4f3c435` | 1 | First `--rename-dynamic-symbols map --output libmapped.so` prints usage, no output created |
| Broader Lean, `7144901123af3edc378850f627909c421c7eee73e7229cf50e7a6bec3c4392e2` | 0 | All phases, final print `changed_rpath` |
| Pinned C++, `dbf608024211f36cac9ec246016cc39ad28be06c872728e4062ae8eee95101e7` | 0 | All phases, final print `changed_rpath` |

## Original and final observations

| Input in the live two-file phase | Original bytes | Original .dynstr offset / bytes | Fresh pool retaining original prefix | GNU bucket count, old / Lean / C++ |
|---|---:|---:|---:|---|
| Provider | 286,520 | 62,856 / 10,978 | 51,871 | 1,031 / 1 / 1,031 |
| Requester | 361,488 | 48,912 / 11,050 | 51,943 | 1 / 1 / 1, always empty |

Neither input has a SysV hash table. No requested terminated target is resident. The least space for these 2,000 distinct target names *alone* is 40,894 bytes including the initial NUL. Distinct strings can share a terminator only when one is a suffix of the other. Keeping just the suffix-maximal names attains the bound. The provider's initial 2,004-name map requires at least 41,038 bytes, or 52,015 retaining the original prefix. Both tools actually produced the prefix-width numbers above. This bounds a string table, without imposing a file length. [Bounded pool growth](../tests/growth/needed-prefix.md)

Every renamed provider definition changes GNU hash. For the original 1,031 buckets, 1,996 of 2,000 definitions change bucket. In original ordinal order, the requested keys form 2,000 contiguous runs across only 828 distinct buckets. The old bucket count and old symbol order therefore cannot both give one contiguous GNU chain per bucket. The broader editor keeps all ordinals and chooses one bucket. Pinned C++ keeps 1,031 buckets and reorders 1,999 definitions. For example `f1` starts at ordinal 104, bucket 27. The renamed definition lands in ordinal 104, bucket 0 in Lean and ordinal 1,057, bucket 545 in C++. The requester's only GNU bucket head remains zero. Its 2,000 matching relocation indices keep their numeric values and resolve the new names. The initial 2,004-name provider map changes the names read by six of its nine relocation rows; their indices are unchanged on these fixtures. [Lean hash construction](../../../editor/Editor/SymbolHash.lean) · [C++ reorder and index transport](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2604-L2739)

Original/original and jointly renamed Lean packages exit 0. Renaming only the provider gives exit 127 on missing `f1929`; renaming only the requester gives 127 on `f1929_special_suffix`. On the successful jointly renamed pair, putting **only the old 14,188 GNU-hash bytes** back in the library preserves its new dynamic names. A direct `dlsym` that succeeded on `f1_special_suffix` fails; running the requester with immediate binding gives 127 on `f1929_special_suffix`. Fixed-index and equal-hash renaming can supply a useful narrower case. A common implementation at the official scope must represent a truthful fresh lookup index as well as names and the elected relocation symbol. [Broader file operation and publication law](../../../editor/Editor/SymbolRename.lean) · [Same-hash source law](HashCongruence.lean)

## Can the selected constructors provide this storage?

For all three target widths, the actual runtime source route succeeds and both `TableExtent.acquire?` modes return `none`. Giving `FirstPath` one absent spelling of equivalent width finds exactly one extension geometry per input and no in-file option. On the DSO, LOAD 0 offers offset/VA 327,680. The plan retains all enrolled raw spans but fails its shared-object page mapping condition at 4, 8, 16, 32 and 64 KiB, so `FirstPath.candidate?` refuses. On the PIE requester, LOAD 2 at offset/VA 361,488 gives an admitted first-RUNPATH candidate at width 51,943. This licenses its single path operation. It supplies neither the required provider storage nor a joint set of rebased symbol and hash-table equations. The evidence supports sharing the bounded table and LOAD interpretations; it does not retire the broader string-pool rewrite or hash reconstruction in this two-file caller. [Executable original-resource probe](tests/OfficialPool.lean) · [Table extent](../../../theory/ElfTheory/TableExtent.lean) · [First-path permissions](../../../theory/ElfTheory/FirstPath.lean)

## Replay

The build used GNU gcc 13 on AArch64 with `PATH=/usr/bin:/bin`, `LC_ALL=C`, a single core and the original configure defaults for C. The original provider SHA-256 was `400c52970f774a279e2586c5b0a15b5bd59e05e63e59d900d0a6f1e319c0a33c`; requester `3832d5697e8174f05c0b4eefcb2bffad4cf7d93c214ef1ac13ca805171293210`. GCC's debug paths embed the original absolute build directory, `/tmp/elf-format-suite.CSK8BBKA/up`. The private fixture and native need not be retained. The reference builder compiles only the pinned translation unit. [Reference compiler command](../../../theory/tests/needed_version.py)

```sh
repo=$PWD
d=$(mktemp -d)
mkdir "$d/up" "$d/reference"
git archive 2b4b49d36 | tar -x -C "$d/up"
export PATH=/usr/bin:/bin LC_ALL=C
(cd "$d/up" && sh bootstrap.sh && ./configure CXXFLAGS="-g -O2 -ffile-prefix-map=$d/up=." && make -C tests -j1 libmany-syms.so many-syms-main)
PYTHONPATH=theory/tests python3 -B -c 'import pathlib,sys,needed_version; needed_version.upstream(pathlib.Path(sys.argv[1]))' "$d/reference"
for tool in "$repo/theory/.lake/build/bin/patchelf-theory" "$repo/editor/.lake/build/bin/patchelf" "$d/reference/upstream"; do
  cp "$tool" "$d/up/src/patchelf"
  (cd "$d/up/tests" && /bin/sh -ex ./rename-dynamic-symbols.sh)
done
cd "$repo/theory"
export PATH="$HOME/.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin:$PATH"
for width in 51871 52015; do lake env lean --run ../research/denotation/symbols/tests/OfficialPool.lean "$d/up/tests/libmany-syms.so" "$width"; done
lake env lean --run ../research/denotation/symbols/tests/OfficialPool.lean "$d/up/tests/many-syms-main" 51943
```

For the bucket counts, extract the provider’s original ordered defined names with `readelf --dyn-syms -W libmany-syms.so | awk '$4=="FUNC" && $7!="UND" { print $8 }'`. Compute GNU hash by starting at 5381 and reducing `(33*h + byte) % 2^32` at each byte. Apply it to each name and to its suffixed name; compare their residues modulo 1,031, and count consecutive runs in the latter sequence. Sorted reverse spellings give the suffix-maximal targets for the independent table bound.

For the stale-index control, retain the broader script's `scratch/rename-dynamic-symbols/env` before running the next tool. Use `readelf -WS` to obtain the original and renamed `.gnu.hash` file offsets. Copy the original section bytes to those offsets in a private copy of the renamed provider (`dd bs=1 skip=OLD seek=NEW count=14188 conv=notrunc`). Put that file under its original library filename in a separate directory and run the renamed requester with `LD_BIND_NOW=1 LD_LIBRARY_PATH="$that_directory"`.
