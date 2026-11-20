# Counted path source usefulness with structured and mapped object observations

On integration `bba776553c647a2301bb445c6b29f02258b9600f`, the original loaded ELF resources imply changed output from the ordinary evidence, placement and final check phases. They also imply successful fresh observation of the selected output's actual initial-object value. Here that value includes nominally declared objects, structural markers and separate lists of declared and runtime-selected object bytes for each page and program-table origin. The distinction matters when a loaded DT_SYMTAB designates a table different from the nominal SHT_DYNSYM. [Actual choice and full conclusion](../source-useful-stored-c49/src/Public.lean) · [Current realization](src/Realize.lean) · [Current object witness](src/ObjectWitness.lean)

The supported source family proves that the relevant object sets are empty in each acquired view. It checks source symbol type, dimensions, selected names/counts and marker restrictions and derives the same fresh observations. Merely finding no relevant nominal section symbol is insufficient. On the 81-byte pool, each of two 8 KiB and two 4 KiB origins independently returns a pair of empty lists. The linked and mapped path rows still differ initially. The same original source condition succeeds for the loaded 513-byte pool with competing counted spellings. A regular one-byte STT_OBJECT is deliberately outside this proof family even though normal publication and native object readback succeed. The independent lower review also exercises three runtime-only refusals. [Qualification and gates](qualification.log) · [Object sources](src/ObjectSource.lean) · [Independent review](../../../lean-api-audits/counted-object-election/README.md)

The exact new executable was run normally on all three original objects in both path modes. Its six output hashes and their loader results match c49. The 81-byte file changes three bytes for RUNPATH and four for RPATH. The loader reports the `stub` prefix while every linked path row carries the complete operand `stub\0libactual-observed-version.so.1`. The 513-byte file's native path becomes `/p`; its independently registered NEEDED consumers include distinct names. The original and output regular-object probes both read byte 192. [Native observations and executable digest](native.json) · [Reconstruction of the controls](../source-useful-stored-c49/native.py)

This result is a source-qualified success theorem for the existing counted scalar choice and its earlier alternatives. The common active row count, finite source-supported selectors, nonempty visible request, single original path occurrence per role, and vacuous object profile bound the argument. General positive object support, whole ELF loader behavior and fully formal filesystem publication remain open. The fixture runs are independent checks of the ordinary filesystem action.

## Cost and reproduction

The public endpoint imports 124 non-SDK modules and 30,575 physical lines. These are 2,897 research lines across 36 modules, 25,900 production lines across 86 modules, and 1,778 Cli lines across two modules. This is an increase of 88 lines over the same c49 endpoint, 46 in research and 42 in production. The executable flag-writer probe imports 33,144 lines. The measured SDK closure remains 2,048 modules and 614,246 physical lines. The shared geometry walk avoids duplicating a second 139-line traversal. All research sources were freshly compiled with warnings as errors against the pinned production import tree. All compiler-reported non-SDK dependencies have source and object digests; the compiled public theorem uses only the three standard axioms. [Counts](cost.json) · [Compilation bindings](bindings.json)

To replay, reconstruct the source tree using the c49 packet, overlay the four changed proof sources in this directory, and supply the built bba checkout. Use an AArch64 Linux host for the native glibc observations.

```sh
prior=../source-useful-stored-c49
mkdir -p "$work/research"
tar -xzf "$prior/reused-sources.tar.gz" -C "$work/research"
cp -r "$prior/src/." "$work/research/"
cp -r src/. "$work/research/"
python3 "$prior/verify.py" --sdk "$sdk" --production "$checkout/lean" --research "$work/research" --work "$work/checked"
python3 "$prior/native.py" --editor "$editor" --work "$work/guests"
export LEAN_PATH="$work/checked/lib"
"$sdk/bin/lean" --run "$work/research/Check.lean" "$work/guests/p1m0.so" "$prior/fixtures/operand-81.bin" "$work/checked"
"$sdk/bin/lean" --run "$work/research/Profile.lean" "$work/guests/competing-513.so" "$prior/fixtures/operand-513.bin"
"$sdk/bin/lean" --run "$work/research/Profile.lean" "$work/guests/regular-object.so" "$prior/fixtures/operand-81.bin"
```
