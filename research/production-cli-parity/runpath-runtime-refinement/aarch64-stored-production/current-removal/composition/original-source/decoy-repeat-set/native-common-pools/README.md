# Ordinary edits that require the common declared extents

On two AArch64 APT fixtures, the 9796eb3d command returns success but the loader searches the wrong directory. The 3d4db3fd command emits the requested RUNPATH and glibc selects the requested provider. Each fixture changes one size word in the original, runnable 1,541-byte decoy before its first edit. The numeric string section and DT_STRTAB start at 2,016. Either the numeric section size or DT_STRSZ is shortened from 1,703 to 1,660. Both DYNAMIC declarations stay at 592 bytes. The request is `GLIBCXX_3.4.32`. Both original executables load system APT 2.8.4. [Exact sources, commands, outputs, numeric reads and glibc choices](one-sided.json.gz)

| Declared section/runtime pool size | 9796 ordinary set, then native APT | 3d4d ordinary set, then native APT |
|---|---|---|
| 1703 / 1703 | requested string, 9.7.6 | identical bytes, 9.7.6 |
| 1660 / 1703 | `LIBCXX_3.4.32`, 2.8.4 | `GLIBCXX_3.4.32`, 9.7.6 |
| 1703 / 1660 | `LIBCXX_3.4.32`, 2.8.4 | `GLIBCXX_3.4.32`, 9.7.6 |
| 1660 / 1660 | requested string, 9.7.6 | identical bytes, 9.7.6 |

The genuine runtime and numerically linked section path agree in each emitted file. All 55 registered symbol names are equal. A separate set on the renamed APT baseline with the same one-sided sizes changes an ordinary missing-`.dynstr` refusal into successful publication and selection of the marked provider. Its request is `libc.so.6`. Shortening only one DYNAMIC extent from 592 to 528 independently produces the corresponding wrong-provider and refusal cases. The equal-size controls and the unmodified package provide positive comparisons. All 24 original inputs and 24 emitted 3d4d files pass the production validator. The candidate's pure setter produces exactly the ordinary 3d4d bytes on all 24. On the unequal-string-pool cases the DYNAMIC-only predecessor refuses to prepare the stored site. [Original and publication validation](selection/validity.tsv) · [9796 pure](selection/old.tsv) · [Common DYNAMIC pure](selection/dynamic.tsv) · [Common DYNAMIC and pool pure](selection/B.tsv)

On the original 52-case matrix, both actual native commands publish 35 sets and 36 removals. Every set status and emitted byte agrees. Sixteen ordinary removals emit different bytes. On the genuine 1,540-byte fallback, 9796 clears both the old tag and its value. The successor clears the tag at 64,976 while retaining the now-inactive value 1,540. Both resulting programs return to system APT 2.8.4. On the genuine 1,541-byte first output, both versions still publish an incorrect repeated set. Those renewed publications resolve to `LIBCXX_3.4.32` and load the system provider. [9796 native matrix](9796-commands.json.gz) · [3d4d native matrix](B-commands.json.gz)

The ordinary executables have SHA-256 `28cb0ca5fd6a68f67b38cd331443615b4d7b774a1bdf6afa513061404d9a5fb4` (9796) and `5a5153ccb9151ba036f341550a39cbac508c82243ef82f1efea3f4e298fcaf46` (3d4d). The private source-reverse build freshly compiled all four changed modules and all ten other transitive clients through Flags and Main, including their 14 C object facets. The 76 inherited modules have identical source and complete selected products to the 9796 parent. We checked 630 module facets, 4,350 compiler artifact bindings and the 93 private-link inputs, including the unchanged POSIX FFI. The tools' native scope is this CLI and its AArch64 kernel consumer. [Complete receipt](bindings.json) · [Final successful build log](build.log)

The first Lake invocation rejected an unsupported command-line option. The first partial checkout omitted the repository's top-level version file, which Flags reads at compile time. The final private build included that file, removed the reverse closure's Lean and native facets and recompiled from its four verified source changes. The replay below uses the corrected command and complete inputs.

## Replay

Use the frozen 9796 native parent cache and its binding receipt, the source checkout containing 3d4db3fd, and the pinned Lean 4.29.1 SDK. Set `WORK` to a new absolute path and the remaining variables described in the script. The cache copy is private. The binding audit can use the recorded original hashes for inherited compiler paths that are unavailable on the replay host. The debugger’s absolute build paths can affect executable hashes on independent builds. [Native build and audit](build-native.sh)

```sh
./build-native.sh
```

Generate the source decoys using the parent packet's instructions. Pass absolute paths to the 9796 and successor CLIs and Lean drivers for the three production revisions. Each Lean driver sets its matching LEAN_PATH and invokes the pinned SDK. Supply the unmodified matching APT and its companion provider on a native AArch64 system. Run from this directory, setting `OUT` to a fresh temporary directory.

```sh
mkdir "$OUT"
python3 ../controls.py --decoys "$FIXTURES" --out "$OUT/old" --cli "$CLI9796" --lean "$LEAN9796" --provider "$PROVIDER"
python3 ../controls.py --decoys "$FIXTURES" --out "$OUT/B" --cli "$CLI_B" --lean "$LEAN_B" --provider "$PROVIDER"
python3 extra.py --fixtures "$FIXTURES" --source /usr/bin/apt --provider "$PROVIDER" --old "$CLI9796" --cli "$CLI_B" --lean "$LEAN_B" --out "$OUT/one-sided" --probes ..
gzip -dc one-sided.json.gz | cmp - "$OUT/one-sided/cases.json"
python3 selection.py --cases "$OUT/one-sided" --old "$LEAN9796" --dynamic "$LEAN_DYNAMIC" --B "$LEAN_B" --out "$OUT/selection"
diff -r selection "$OUT/selection"
```
