# An admitted eager RUNPATH edit can change a loader-required version name

The eager setter proves the requested RUNPATH, ordered retained string and symbol labels, exact MAIN/JMPREL relocation rows, their selected symbol names, and the eager ordinal/masked-version-index lists. The source qualifier reads source bytes and checks proposed write intervals against the elected readers. The proof derives successful target reading for both stored and fresh branches. A loader can distinguish two files satisfying this effect. [Public theorem](../eager-versym-retention/EagerRunpath.lean) · [Source qualifier](../eager-versym-retention/EagerReadyMain.lean) · [Masked halfword observation](../eager-versym-retention/EagerVersym.lean)

On the installed AArch64 apt, version index 7 requires `GLIBC_2.34` from libc. Duplicate that name in the existing dynamic string table at offsets 3697–3706, and redirect its single Vernaux name offset to the copy. Its hash, version number and provider retain their source values. Its terminating NUL is at 3707. The resulting executable still runs `apt --version` successfully. [Reproducible source generator and checks](control.py)

| Source, request and actual placement | Lookup name in edited file | Native status |
|---|---|---:|
| Alias source, fresh `$ORIGIN/lib` | `GLIBC_2.34$ORIGIN/lib` | 1, required version missing |
| Same source, stored `libc.so.6` | `GLIBC_2.34` | 0 |
| Copy and its terminating NUL one byte earlier, fresh `$ORIGIN/lib` | Original version accepted | 0 |
| Alias source, production 97d7995 or upstream C, `--set-rpath '$ORIGIN/lib'` | `GLIBC_2.34` | 0 for both |

Both research branches constructed literal source Ready before the edit. Both retained every elected relocation row and ABI-policy symbol name, and all 29 MAIN and 25 JMPREL masked indices. The fresh write starts exactly on the terminating NUL. Source and accepted target differ on the actual required name and native execution outcome. A claim about package version lookup therefore needs the strings reached from version requirements, including the terminators. A disjoint source footprint suffices for byte framing. A shared endpoint on which both readers obtain their required value can also be safe. The official and current production setters independently choose successful realizations on this same source and request. [Native source/target outcomes](native.json) · [Independent production/C comparison](comparison.json) · [glibc eager masked lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/do-rel.h#L115-L129) · [glibc reads provider and requirement names](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L174-L215) · [glibc compares hash and string](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L94-L106)

The independent fresh overlay rebuilt all fifteen selected sources against the established generic parent. The build audited 142 owned declarations using the standard axiom set, checked 2,546 actual transitive project bindings and recorded 6,300 available artifact bindings. The independently replayed eight earlier cases covered both branches, changed and equal overlap, counted relative and absent VERSYM. The theorem/CLI source closure is 194 modules and 20,667 physical lines against the earlier generic pair's 187 modules and 20,287 lines. Some source modules locally disable Lean's concrete-instances style linter. These measurements include proofs. [Binding audit](checked.json) · [Actual compiler closure](compiler-dependencies.json.gz) · [Full available inputs](all-bindings.json.gz) · [Cost](cost.json) · [Eight replay results](controls.json.gz)

## Reproduction

Use the source package and recovered Lean 4.36.0-rc2/mathlib pinned by its parent. `PARENT_IMPORTS` is the established generic artifacts directory. `PARENT_SOURCE` is the corresponding reconstructed generic source. `FRESH` must be a new path and `OUT` an existing directory. The native example uses the pinned Ubuntu arm64 apt SHA in the control and its installed libraries. `compare.py` accepts the generated alias source in the newly created `version alias …` directory and the pinned production/C executables. [Parent reconstruction](../eager-versym-retention/README.md)

```sh
P=../eager-versym-retention
python3 build.py "$P" "$PARENT_IMPORTS" "$PARENT_SOURCE" "$LAKE" "$MATHLIB" "$FRESH"
python3 "$P/replay.py" --lake "$LAKE" --mathlib "$MATHLIB" --imports "$FRESH/imports" --out "$OUT"
python3 control.py "$P" "$LAKE" "$MATHLIB" "$FRESH/imports" "$OUT"
python3 compare.py "$ALIAS" "$PRODUCTION" "$UPSTREAM" "$OUT"
```
