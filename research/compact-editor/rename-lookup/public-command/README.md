# Symbol rename on a running package

The compact command at `d1d50fec3` and upstream `2b4b49d36` both rename 2,000 dynamic symbols, change the provider and importer together, run the relocated package with eager binding and reverse the map in the opposite file order. Pairing the new importer with the original provider fails with `f1929_special_suffix` unresolved. The other mixed pair fails with `f1929` unresolved. Both matched pairs exit 0. [Commands and readers](package.py) · [Execution records](receipt.json.gz)

**The official test alone accepts an identity implementation.** We ran the unmodified script with a shim that ignores every rename, copies an output when requested and delegates the unrelated path edit to C++. It exited 0. The script strips a suffix wherever it is present, and jointly unchanged dependencies can run. The additional test checks all 2,000 changed names, executes both mixed pairings and uses `dlsym` to find the renamed function. [Official script](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/rename-dynamic-symbols.sh) · [Executed shim and transcript](receipt.json.gz)

GNU, SysV and dual-hash libraries each expose two versions of `vapi`. Renaming both to `fresh_package_name` gives 22 from `dlsym`, 11 and 22 from `dlvsym(V1/V2)` and 22 from a function pointer written by a relocation. The same map renames the ABS symbol `V2` while the version-definition name stays `V2`. A request targeting an existing separately defined `padding_export_10` refuses before changing the destination. The guard is sufficient only. On distinct source names `old_one@V1` and `old_two@@V2`, upstream's shared target `joined_name` gives default/V1/V2/relocation values 22/11/22/22; compact refuses the map. [Tests](../../../../editor/tests/rename.py) · [Native reader](../../../../editor/tests/rename_lookup.c) · [Lookup observation](../../../../editor/Editor/SymbolRename.lean)

**Clearing version assignments changes the result.** The two former versions of `vapi` compete as ordinary global definitions. GNU and dual-hash sources give 22 for the default and relocated call. Renaming to `fresh_api` gives 11 upstream and 22 on the intermediate `56b7d066`. On pure SysV all three results are 11. The corrected `597c4320` refuses this rename on all three inputs. A change to an unrelated name can also affect lookup on upstream: `padding_export_10 → fresh_padding` preserves the unchanged winner throughout, but `padding_export_10 → unrelated_fresh_name` changes GNU/dual `vapi` from 22 to 11 upstream, while compact retains 22. Both editors keep the SysV winner 11. [Standalone and compound callers](../../clear-version/README.md) · [Exact requests and outcomes](receipt.json.gz)

One source pair differs only in the GNU bucket heads. Both original dynamic symbol tables contain the same two definitions. The compact command changes the stored name on both sources. The normal output exposes the retained function returning 37 and the renamed function returning 41. With zero heads both lookups stay absent. Other tests distinguish a changing hash byte read through an exported object from its unchanged neighbor. [Maintained tests](../../../../editor/tests/rename.py) · [glibc lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L377-L409)

## Work on an installed C++ library

On `libstdc++.so.6.0.33`, each row starts from a fresh original. We inspect the emitted bucket head and chain termination and verify glibc resolves the definition at the reported ordinal. These are visited chain words for the identified successful lookup. [Public replay](package.py) · [Measured library and outcomes](receipt.json.gz)

| Request and command | GNU buckets | Ordinal | Chain words |
|---|---:|---:|---:|
| Original `_ZNSt11range_errorD1Ev` | 2,044 | 6,282 | 4 |
| Compact, `fresh_range_error_destructor` | 1 | 6,282 | 6,074 |
| Upstream, `fresh_range_error_destructor` | 2,044 | 4,849 | 2 |
| Either, `fresh_same_bucket_5983` | 2,044 | 6,282 | 4 |

The compact realization keeps ordinal identity and may need many more chain comparisons. The same-bucket neighbor holds both the count and the ordinal fixed. [Actual table construction](../../../../editor/Editor/SymbolHash.lean)

Run `python3 -B package.py EDITOR /absolute/upstream/tests/many-syms-main /absolute/upstream/tests/libmany-syms.so` on the tested GNU ELF64 little-endian toolchain. The installed-library probe uses the host compiler's `libstdc++.so` and the selected AArch64 symbol. One configured copy of upstream supplied C++, the fixture pair and official tests. The host was AArch64 Linux, 4 KiB pages, bfd 2.42 and glibc 2.39. The independent installed Nix hello, Conda zstd and libzstd DEBUG records stay bound to their earlier `e8465c6c1` run. [Official suite](../../../../editor/tests/upstream-suite.json) · [Maintained entry](../../../../editor/tests/comparison.py)
