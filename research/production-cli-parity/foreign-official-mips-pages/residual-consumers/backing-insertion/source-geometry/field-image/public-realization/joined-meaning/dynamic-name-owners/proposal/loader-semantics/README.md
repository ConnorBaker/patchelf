# Nine-name acceptance: loader discriminator

Independent review of production candidate **aecca572614736356793a17bed14c765ab435e5d**. Its actual proof describes preservation of selected ordered named referents and the existing grouped version/symbol readings. Those are appropriate finite observations; they do not promise equivalent library selection under arbitrary external packages, successful audit initialization, or arbitrary audit callbacks. No implementation change is proposed by this review.

The existing MIPS application and providers come from Git `471decca`; the six provider original/output files are the exact fixtures of `6acfd4e7d` (ordinary and forced edits). The stock guest is Ubuntu glibc 2.39-0ubuntu8. No source compiler, assembler, linker, native editor build or Lean rebuild was run.

| Actual guest case | Original | Edited ordinary | Edited forced |
|---|---:|---:|---:|
| AUXILIARY `libbar.so`, alternate exports `foo` | 34 | 34 | 34 |
| AUXILIARY `/nonexistent`, same alternate | 46 | 46 | 46 |
| No AUXILIARY, same alternate | 46 | — | — |

The alternate provider reuses the original `bar` machine code as a dynamically exported `foo` alias and rebuilds its SysV symbol hash. It changes no instructions. `foo` in the ordinary libfoo calls `bar` and returns 46; the auxiliary lookup directly selects the alias and returns 34. This is a genuinely evaluated AUXILIARY effect preserved on both candidate outputs, beyond simply reading back a tag's string. It is one package/environment control, not universal loader adequacy.

A separate AUDIT discriminator puts `DT_AUDIT` naming an existing ordinary DSO in either libfoo or the main executable. Both exit 46. The DSO case has empty stderr; the main case reports missing `la_version` and ignores the invalid auditor. Therefore the prior AUDIT-bearing DSO's successful guest run alone does **not** establish that its audit module was loaded or evaluated. This test establishes an attempted main-program audit load, not successful audit callbacks.

## Primary implementation sources

* [GNU ld `--auxiliary` and `--audit`](https://www.sourceware.org/binutils/docs/ld/Options.html): optional alternate symbol provider; a linked audit-bearing DSO causes a `DT_DEPAUDIT` output entry. The latter is a link-time propagation operation, not something this binary editor or fixture performs.
* [glibc 2.39 `elf/dl-deps.c`](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-deps.c): `_dl_map_object_deps` handles active AUXILIARY rows; missing auxiliary errors are ignored, available maps are inserted before the filter in the lookup list.
* [glibc 2.39 `elf/rtld.c`](https://github.com/bminor/glibc/blob/glibc-2.39/elf/rtld.c): startup `audit_list_add_dynamic_tag` is called for `main_map`'s AUDIT and DEPAUDIT, then `load_audit_modules`. It does not scan each dependency's AUDIT during this startup path.

These source claims concern the pinned glibc loader, not every ELF implementation. Name preservation also does not model dynamic-token expansion, search paths, optional-library availability or audit namespaces. The new acceptance is supported as named-referent retention, with the live AUXILIARY control above; stronger loading/evaluation claims must be qualified.

## Replay and failed harnesses

`python3 replay.py --repo /path/to/patchelf-lean-rebased [--kit /path/to/existing/kit]`

Without `--kit`, the script uses the existing three-file verified retired-package recovery helper; no download/build is requested. It extracts only three original ELF files and six exact provider fixtures, runs nine cases and compares all hashes/stdout/stderr/exit records, then removes its scratch directory automatically. `providers.tar.gz` deliberately contains only those six files. `failed-harness.json` retains the earlier manual-loader and unsuitable-symbol-mutation failures and the corrected mistaken expected return value; none counts as semantic evidence.
