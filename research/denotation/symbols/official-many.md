# What does a package-wide dynamic-symbol rename require?

The official test generates 2,000 exported functions and a requester that calls each one. Its first map also renames four weak undefined symbols in the library, then reverses all 2,004 names. The test compares sorted dynamic names and ordered relocation-name columns through both edits. A second map renames only the 2,000 definitions, in both original files. The relocated requester must start with immediate binding and call them all. Finally a nonexistent map entry must permit a simultaneous path SET on the original library. [Pinned test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/rename-dynamic-symbols.sh) · [Pinned fixture rules](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/Makefile.am#L250-L269)

| Ordinary AArch64 command | Exit | First or final observation |
|---|---:|---|
| Selected Lean, `5e0f56db314bcde9432802e432017b6d2e907da02e63a43b4fb5480ee4f3c435` | 1 | First `--rename-dynamic-symbols map --output libmapped.so` prints usage, no output created |
| Broader Lean, `7144901123af3edc378850f627909c421c7eee73e7229cf50e7a6bec3c4392e2` | 0 | All phases, final print `changed_rpath` |
| Pinned C++, `dbf608024211f36cac9ec246016cc39ad28be06c872728e4062ae8eee95101e7` | 0 | All phases, final print `changed_rpath` |

## Which file does a public rename read?

Upstream opens the raw map pathname while parsing the option. Repeated options accumulate one map. Each line contributes its first two whitespace-delimited byte strings; extra fields are ignored. A whitespace-only line stops this open immediately. A missing second field, duplicate source (including across opens), or an `@` in either name gives an error before any ELF input is modified. Duplicate destinations can parse. Every symbol consults the map once using its name at entry to the rename phase. A chain or swap therefore preserves the identities of multiple original symbols. Whether a merged destination preserves a particular lookup depends on versions and the eligible definitions. The existing stream tests distinguish opening a literal map from a stat-sized `@file` argument and stopping on a blank from waiting for EOF. [Pinned parser](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3239-L3265) · [Byte-stream and FIFO controls](../../compact-editor/raw-argv/response-size/map-stream/line-reader/README.md) · [Chains, swaps and versioned collisions](../../production-cli-parity/dynamic-symbol-map-review/README.md)

The ordinary command applies rename after the interpreter, path, dependency, symbol-version, flag, DEBUG and cache phases. SONAME and path printing occur before changing their own fields; NEEDED printing precedes removing, replacing or adding those dependencies. Earlier stdout can survive a later file error. With nonempty `--output`, the command requires one input and writes it even on a no-op. With several input filenames it reads, edits and publishes each in order, so an error on the second can leave the first edited. A matched identity map can also mark the C++ file changed. The official forward/reverse pair needs its **own forward output** to support the reverse, and its live two-file phase needs both the original provider and original requester to succeed in operand order. Its SET phase uses an absent source name. This entry covers one GNU-hash ELF64LE pair; the script does not exercise colliding destination names, binary map encodings or FIFO timing. [Pinned per-file schedule](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2989-L3058) · [Official operations](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/rename-dynamic-symbols.sh)

A genuinely matching map distinguishes the preceding SET. On the exact official provider, run `--print-rpath --set-rpath '$ORIGIN/nix-private' --rename-dynamic-symbols live --output libmany-syms.so ORIGINAL` and interchange the two edit flags. Both the broader Lean and pinned C++ produce the same bytes across their respective flag orders, print the original empty line, retain the new RUNPATH on a following print, export exactly the renamed 2,000 functions, and run the jointly renamed requester with immediate binding. The original DT_STRTAB VA is 0xf588. On the path-only intermediate it is 0x501d8 (broader) or 0x53f18 (C++); the final VAs are 0x601f8 and 0x60780 respectively. The selected baseline's ordinary path-only edit also succeeds and moves DT_STRTAB, to 0x23c84. Its combined request fails in argument parsing with empty stdout and the output sentinel intact. Reusing a roster from the command's original input requires a transport law establishing that the post-SET roots select it. A proof about a standalone rename supplies no such law. [Original substrate and path reader](../../../theory/ElfTheory/FirstPath.lean) · [Public CLI](../../../theory/ReplacementCmd.lean)

Two subsequent selected-command experiments exercised that intermediate. The first gained the complete official script but refused the active-map compound after printing its original empty line. The second retained the pool origin from SET, 0x23c84, while growing its extent; both argv orders produced the same renamed provider, preserved its path and ran all 2,000 eager calls. Both experiments had identical results on every official script and produced identical bytes for all five outputs of the symbol-rename script. [Frozen builds, admission, output hashes and scope](ordinal-command-suite.json)

## Original and final observations

| Input in the live two-file phase | Original bytes | Original .dynstr offset / bytes | Fresh pool retaining original prefix | GNU bucket count, old / Lean / C++ |
|---|---:|---:|---:|---|
| Provider | 286,520 | 62,856 / 10,978 | 51,871 | 1,031 / 1 / 1,031 |
| Requester | 361,488 | 48,912 / 11,050 | 51,943 | 1 / 1 / 1, always empty |

Neither input has a SysV hash table. No requested terminated target is resident. The least space for these 2,000 distinct target names *alone* is 40,894 bytes including the initial NUL. Distinct strings can share a terminator only when one is a suffix of the other. Keeping just the suffix-maximal names attains the bound. The provider's initial 2,004-name map requires at least 41,038 bytes, or 52,015 retaining the original prefix. Both tools actually produced the prefix-width numbers above. This bounds a string table, without imposing a file length. [Bounded pool growth](../tests/growth/needed-prefix.md)

Every renamed provider definition changes GNU hash. For the original 1,031 buckets, 1,996 of 2,000 definitions change bucket. In original ordinal order, the requested keys form 2,000 contiguous runs across only 828 distinct buckets. The old bucket count and old symbol order therefore cannot both give one contiguous GNU chain per bucket. The broader editor keeps all ordinals and chooses one bucket. Pinned C++ keeps 1,031 buckets and reorders 1,999 definitions. For example `f1` starts at ordinal 104, bucket 27. The renamed definition lands in ordinal 104, bucket 0 in Lean and ordinal 1,057, bucket 545 in C++. The requester's only GNU bucket head remains zero. Its 2,000 matching relocation indices keep their numeric values and resolve the new names. The initial 2,004-name provider map changes the names read by six of its nine relocation rows; their indices are unchanged on these fixtures. [Lean hash construction](../../../editor/Editor/SymbolHash.lean) · [C++ reorder and index transport](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2604-L2739)

Original/original and jointly renamed Lean packages exit 0. Renaming only the provider gives exit 127 on missing `f1929`; renaming only the requester gives 127 on `f1929_special_suffix`. On the successful jointly renamed pair, putting **only the old 14,188 GNU-hash bytes** back in the library preserves its new dynamic names. A direct `dlsym` that succeeded on `f1_special_suffix` fails; running the requester with immediate binding gives 127 on `f1929_special_suffix`. Fixed-index and equal-hash renaming can supply a useful narrower case. A common implementation at the official scope must represent a truthful fresh lookup index as well as names and the elected relocation symbol. [Broader file operation and publication law](../../../editor/Editor/SymbolRename.lean) · [Same-hash source law](HashCongruence.lean)

## Can the selected constructors provide a prefix-preserving table?

For all three target widths, the actual runtime source route succeeds and both `TableExtent.acquire?` modes return `none`. Giving `FirstPath` one absent spelling of equivalent width finds exactly one extension geometry per input and no in-file option. On the DSO, LOAD 0 offers offset/VA 327,680. The plan retains all enrolled raw spans but fails its shared-object page mapping condition at 4, 8, 16, 32 and 64 KiB, so `FirstPath.candidate?` refuses. On the PIE requester, LOAD 2 at offset/VA 361,488 gives an admitted first-RUNPATH candidate at width 51,943. This licenses its single path operation. The negative DSO result applies to the prefix-preserving widths tested here. The original fixed-address pool and freshly elected index can be observed separately; the following experiment varies that assumption. [Executable original-resource probe](tests/OfficialPool.lean) · [Table extent](../../../theory/ElfTheory/TableExtent.lean) · [First-path permissions](../../../theory/ElfTheory/FirstPath.lean)

## Can the original pool stay at its address while live indices move?

Yes on the provider. Between its RX file end 0x23c84 and RW start 0x2fe30 are 49,580 zero bytes outside every declared section. Independently packing the *final* names and assigning their indices gives the following results. The requester must also retain both NEEDED spellings, the `libc.so.6` GNU version owner and the `GLIBC_2.17` and `GLIBC_2.34` auxiliary names. The library has no such dynamic or version-name operands. [Original roster and wire assignment](tests/official-compact.py)

| File, map | Compact .dynstr | Placement | Fresh broader symbol reading | Immediate-binding result on jointly edited pair |
|---|---:|---|---|---:|
| Provider, definitions | 40,978 | In-file RX tail at 146,564 | Matches requested names, descriptors, versions, lookup and other named readings | 0 |
| Provider, definitions + weak | 41,038 | Same | Matches | 0 |
| Requester, definitions | 41,050 | EOF at 361,488 | Refuses at DYNAMIC backing | 0 |
| Requester, definitions + weak | 41,110 | Same | Same refusal | 0 |

The selected `TableExtent.acquire?` refuses all four compact requests in both modes. Its moved-tail reader requires the new range to have the required backing in the **original** LOAD maps, including 4 KiB. The selected `FirstPath` chooser also qualifies the *extended* mapping. Its provider in-file offer, binder and checked one-path candidate succeed at both widths. All five shared-map comparisons pass. Its provider EOF alternative fails all five. On the requester, the analogous gap is 26,916 bytes. The EOF offer passes the executable's license; the shared-object map comparison would fail at every page size. The first LOAD then nominally covers the unchanged `PT_DYNAMIC` at 0x3bf18 alongside the original second LOAD. GNU's running loader elects the later pages. The broader reader requires a unique nominal LOAD at that interval and the **next ordinary reverse rename** fails there. Extending the second LOAD raises a separate obligation: its last eight initialized zeros overlap the file bytes of `.comment`. No second layout for that file was assumed. [Tail checks](../../../editor/Editor/Header.lean) · [Shared map and fitting conditions](../../../theory/ElfTheory/FirstPath.lean) · [Broader unique LOAD](../../../editor/Editor/Linkage.lean)

The comparison constructs both files from the originals. It borrows the actual selected path plan's section-symbol, directory, LOAD and tail assignments. It replaces the plan's single-path tape and prefix-preserving payload with the compact bytes, operand indices, `DT_STRTAB` and `DT_STRSZ`. It calls the broader editor's actual hash serializer on the original and wanted symbol roster. No bytes are copied from a successful rename output. The provider keeps its 286,520-byte file size, every original pool byte, and every symbol ordinal. The complete fresh broader reader checks this particular result. The source-level success and retention theorem for the dummy RUNPATH plan does **not** prove the additional rename writes. [Executable construction](tests/OfficialPool.lean) · [Fresh broader meaning](../../../editor/Editor/SymbolRename.lean)

The normal broader command reversed the compact full-map provider, restoring all original dynamic names and relocation names; a subsequent SET with a missing map entry printed `changed_rpath`. Both compact providers ran with an independently renamed broader requester under immediate binding too. Returning to the original provider with the renamed requester fails lookup. The concrete family can reuse the selected LOAD and section binder instead of invoking `Dynamic.edit` for provider pool placement; source qualification, index substitutions, truthful hashing and the broader requester's continuation remain separate obligations. This comparison uncovered no whole-command removal.

**An independently held index changes which packing works.** Provider symbol 104 has `st_name = 85` at file and VA 17,184. In the definitions-only case a measured live `dladdr` base plus the old pool VA and 85 still reads `f1`. The new pool plus 85 reads `f1000_special_suffix`; taking the actual new index 8,248 reads `f1_special_suffix`. Ordering the four original weak spellings first and the requested `f1` spelling next preserves the word 85 at precisely the same total width. That second provider passes the full fresh broader reading and all 2,000 eager calls. The shell script itself enrolls lookup and calls; an external consumer holding that original index distinguishes the files. [Original fields and alternate order](tests/official-compact.py)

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

The independent Lean allocation without deduplicating repeated nonempty roles also ran through this exact construction. [Original field assignment and source law](fresh-spellings.md) Copy its pool to `CASE/table`. Apply each decimal `(file offset, width, index)` to the original as a little-endian word and save `CASE/indices`. With the same map and geometry, both actual DSO outputs again matched the fresh broader observation: definitions-only `a1fe99c9a456c48899b1cc636f99e7d9306d617664f26fb6d2a2bdb6f74a7a49`, all `a3212b104c82aab30eb485f974200f62784dda52c52a996bae4fe4b8e585cd05`. Each ran with the 41,060-byte-pool requester `f95c41bdc96a25ed640dbe7cc596cfaf1882ab580e68eb46376d32a209e43784` under immediate binding. Its duplicate `libc.so.6` version-owner spelling costs ten bytes beyond the shared-index wire and leaves the broader DYNAMIC reread refusal unchanged.

To reproduce the compact comparison from the two original tests above, generate the ordinary maps and run the research constructor on each original, with the pinned Lake on PATH. Each final file is `$case/out`. Install it under its original basename in a private directory, chmod the requester executable, and run it with `LD_BIND_NOW=1 LD_LIBRARY_PATH="$private"`. For the equal-width held-index control add `--hold-f1` to the Python call on the original provider and definitions-only map. No new compiler build is needed.

```sh
probe="$repo/research/denotation/symbols/tests"
(cd "$d/up/tests"; nm -D --defined-only libmany-syms.so) | awk '{print $NF}' | cut -d@ -f1 | sort -u | awk '{print $1,$1"_special_suffix"}' > "$d/live"
(cd "$d/up/tests"; nm -D libmany-syms.so) | awk '{print $NF}' | cut -d@ -f1 | sort -u | awk '{print $1,$1"_special_suffix"}' > "$d/all"
cd "$repo/theory"
for m in live all; do
  for f in libmany-syms.so many-syms-main; do
    case_dir="$d/$m-$f"
    python3 -B "$probe/official-compact.py" "$d/up/tests/$f" "$d/$m" "$case_dir"
    lake env lean --run "$probe/OfficialPool.lean" "$d/up/tests/$f" "$(wc -c < "$case_dir/table")" "$d/$m" "$case_dir"
  done
done
```

## Which LOAD supplies the bytes of the existing DYNAMIC table?

The compact full-map requester has two nominal file origins for virtual address 0x3bf18. The earlier RX LOAD proposes file offset 0x3bf18. The later RW LOAD supplies 0x2bf18 in every compatible page interpretation, as advertised by the DYNAMIC directory. The original broader editor failed the reverse rename because two callers demanded a unique LOAD and discarded the returned owner. Changing only `Dynamic.geometryLoad` repaired the public symbol reading (2,009 names) but the write still failed in `Dynamic.memorySupport`. Changing the two **read validations** admits the ordinary reverse rename. The pool-placement caller at `load ← backing ps st` still needs the owner. The unique-owner branch keeps its previous result or error priority. Only the fallback requires a nominal readable witness for the advertised whole extent plus the same effective byte origin in every compatible world. [Original linkage and backing](../../../editor/Editor/Linkage.lean) · [Both read validations and placement](../../../editor/Editor/Dynamic.lean) · [Selected byte-interval election](../../../theory/ElfTheory/NeededRead.lean)

The broader trial returned a 511,399-byte requester (SHA-256 `2cb408cb1a55d8839274a8c2248cf368a9aa2609284bf6545e80fec920c20282` on the original build paths). The compact pair and the reversed pair both executed all 2,000 calls with lazy and immediate binding. The opposite provider exited 127. With and without original-phase `--print-needed`, both native editors also produced exactly the same status, stdout, stderr and file bytes on each of three formerly successful operations: forward provider, forward requester and reverse compact provider. The existing runtime support check covers the 448 bytes through the first stop. A source backing those 448 bytes but leaving the rest of the declared 512 bytes in BSS still executes on this host and fails the full-extent contract. Moving the file-backed boundary to 512 succeeds. Two other sources differ at a single LOAD offset byte. Both execute on the 4 KiB host but only one gives the declared DYNAMIC bytes across all five compatible page sizes. [Running scope controls](tests/load-origin-worlds.py)

| Alternative from the same sources | Broader lines / bytes added | Selected lines / bytes added | Union lines / bytes added |
|---|---:|---:|---:|
| [Share the complete origin election](tests/effective-dynamic.patch), native tested | 21 / 1,187 | 5 / 336 | 11 / 640 |
| [Validate the known origin directly](tests/declared-dynamic.patch), kernel compared | 8 / 526 | 0 / 0 | 8 / 526 |
| [Share the nominal origin, validate the declared bytes](tests/nominal-dynamic.patch), kernel compared | 10 / 578 | 0 / 12 | 5 / 351 |

These are complete maintained caller/proof-graph **deltas**. None retires a file operation. The last version moves the original five-line `nominal` interpretation into Header. Both products use it and the broader editor reuses its existing effective-page check. The native tested was `4f0ce681fb29f30f72d0b274c023df594b017fdf5cc846cb612073fb2aa968ae` from the first alternative. Its new predicate equals each other predicate on every directory and entry. The separately archived comparison is migration evidence (189 Lean lines). For the full election, the original selected reader including its failure and acquisition behavior is definitionally unchanged. For the declared origin, any successful positive-width read on a fixed page size fixes one physical origin at the first page; Lean's `List.findSome?` existence laws then make the first successful witness sufficient. The proof covers empty widths and absence of compatible page sizes. Rounded-page visibility alone admits bytes beyond every nominal LOAD. [All-input comparisons and missing-nominal control](tests/EffectiveDynamic.lean)

To replay, use the compact pair and `$probe` built above. Each alternative applies independently to the source at `2cd39fa7d`. Use a private copy with the **first** patch for the comparison proof, as it exposes both source meanings under the same names. The default executable target named here is the broader editor.

```sh
(cd "$repo" && git apply "$probe/effective-dynamic.patch")
(cd "$repo/editor" && lake build)
(cd "$repo/theory" && lake build && lake env lean --run "$probe/EffectiveDynamic.lean" "$d/all-many-syms-main/out")
awk '{print $2,$1}' "$d/all" > "$d/reverse"
tool="$repo/editor/.lake/build/bin/patchelf"
"$tool" --print-needed --rename-dynamic-symbols "$d/reverse" --output "$d/restored" "$d/all-many-syms-main/out"
python3 -B "$probe/load-origin-worlds.py" "$tool" "$d/all-many-syms-main/out" "$d/all-libmany-syms.so/out"
```

## Which weak bindings survive the two official maps?

The official library has four AArch64 GLOB_DAT relocations through undefined weak symbols. The definitions-only map keeps their four spellings. The full map also appends `_special_suffix` to the imports. After `dlopen(RTLD_NOW)` in a fresh glibc process with the host libc, the original and definitions-only DSOs hold libc’s `__cxa_finalize` at module offset `0x3ffc8`. In the full-map DSO the same slot holds zero. The 2,000 exported function calls can still succeed. An installation promising to retain that binding also needs a provider for the translated query in the enrolled scope. [Pinned upstream map selection](../../../tests/rename-dynamic-symbols.sh) · [gABI symbol binding](https://gabi.xinuos.com/elf/05-symtab.html#symbol-binding) · [glibc AArch64 relocation](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/aarch64/dl-machine.h#L169-L187)

Holding the original numeric indices asks a separate question about the new string table. The relocations use symbol ordinals 3 through 6 and original indices 70, 44, 16 and 1. The first 85 bytes of the original table already realize all four names for the definitions-only map. With the full map and all four indices held, `__gmon_start___special_suffix` at index 1 requires byte 115 at position 16. The renamed `_ITM_deregisterTMCloneTable` at index 16 requires byte 95 there. This rules out any table satisfying those four additional numeric subscriptions. It gives the same finite coordinate consistency test used by the shared assignment theorem. [Decoded original and actual live slots](tests/weak-bindings.py) · [Assignment law](../../../theory/ElfTheory/Coordinates.lean)

Run this on the original library and the two provider outputs from the reproduction above. It verifies the names, the conflicting byte and the loaded pointer in an independent process for each DSO.

```sh
python3 -B "$probe/weak-bindings.py" "$d/up/tests/libmany-syms.so" \
  "$d/live-libmany-syms.so/out" "$d/all-libmany-syms.so/out"
```
