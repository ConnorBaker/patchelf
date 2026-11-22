# Place the pool where the original version consumers permit the write

On the installed Conda libzstd, a single changed DT_VERSYM points at the end of the executable LOAD. The AArch64 process reads zeros in that mapped page padding. The selected path setter used the same address for its new string pool. Its final check correctly detected changed relocation bindings. A later placement preserves the original version bytes and publishes the requested RPATH. The frozen product is `70ce8a2c53d26226b56fe4e19aad40a88c8ff392`. The executable baseline is `74a206848bb27d4897bb98225b56bb5916509916`. [Original, selected and upstream observations](../README.md) · [Candidate source change](adaptive-placement.patch) · [Native build and tests](native-70ce8a2c5/README.md)

## Consumer equation

For an original required byte at virtual address `v` with value `b`, a pool starting at `a` agrees when every payload byte it assigns to `v` equals `b`. Each registered runtime role selects its own DT_VERSYM and relocations, and reads the symbol's two bytes through its own LOAD interpretation. The search deduplicates equal address/value pairs. Two roles expecting different values at the same address retain both constraints. It bounds the candidate starts by the original file's zero space and the string pool's alignment. The ordinary handler tries its established realization first and uses this search on failure. [Pointwise equation and least-position law](Least.lean) · [Selector and caller](adaptive-placement.patch)

The original Conda source enrolls 400 relocation occurrences per runtime role, covering 391 distinct ordinals and 782 distinct byte requirements. The maximal ordinal is 635. The first pool byte is zero. Placing it at displacement 1,271 overlaps one version byte and keeps its value. At 1,270 the high byte of ordinal 635 changes, so the checker refuses the file and a separate process receiving those diagnostic bytes faults during loading. At 1,272 the pool is disjoint. Both accepted files keep DT_VERSYM at `0xf0068` and round-trip 15,000 bytes. The executable loaded on this host uses 4 KiB pages. The other four registered page sizes are modeled reads. GNU readelf warns about the original pointer outside the nominal LOAD extent. [Original-byte enumeration](../pool-starts.json) · [Retained-import and direct-placement readings](verification.json) · [Independent process measurements](../placed-native.json)

| Original | Selected outcome | Source-derived outcome | Consumer evidence |
| --- | --- | --- | --- |
| Installed libzstd | Published | Same output bytes | libzstd round trip |
| libzstd with moved DT_VERSYM | Refused | First compatible displacement 1,271 | All 1,272 runtime version bytes retained |
| Same input with a nonzero byte immediately after the 1,271 payload | Refused | Same displacement and requested RPATH | Disjoint 1,272 exceeds available zero space |
| Same input with the obstacle one byte earlier | Refused | Refused, output absent | Every in-budget placement conflicts |
| Plain 5,992-byte GNU-ld DSO | Published | Same output bytes | Native function calls getpid and returns 42 |
| Same small DSO with DT_VERSYM moved | Refused | First compatible displacement 3 | Native function returns 42 and the loaded halfword stays zero |

All six runs used `--force-rpath --set-rpath '$ORIGIN/../lib' --output DEST SRC`. The independent selected native executable validated and printed the results of the new public VM runs. The native suite subsequently exercised the change through the built executable. The upstream output for the libzstd control loaded successfully while restoring the version pointer to the named section, which selects a different version vector. [Literal public matrix](public.json) · [Tight-resource control](../tight-placement.json) · [Genuine package and upstream runtime measurements](../native-load.json) · [Compiled candidate controls](native-70ce8a2c5/README.md)

## What Lean proves

The first arm of the revised ordinary move and the original relocated-import reader are definitionally equal to their previous definitions. A successful earlier move wins with exactly its previous bytes. For the fallback, `existsFromOriginal` starts from the source role, its acquired reads, positive alignment, an incompatible default and the existence of any compatible aligned position in the original zero budget. It proves that the actual selector returns a compatible position and that every earlier aligned position conflicts. `leastFromOriginal` identifies the returned address when the least position is known independently. [Priority comparison](priority.py) · [Actual source acquisition](acquire.py) · [Least compatible placement](Least.lean)

`ordinaryFromOriginal` connects that address to the exact expression in the normal handler. It assumes the earlier move refused, the original passed cache/machine/section/role admission, and the linked owner and unique placement LOAD supplied the pool and gap resources. Its conclusion is an equality of computations. At the chosen address the actual writer still checks field bounds, source-exclusive vacancy, write agreement, protected reads, fresh owners and installed indices. Cleanup and final validation check DYNAMIC string and symbol meaning, policy, relocations, initial object values, version needs and bindings, trailer, sections and cache. The theorem does not derive these residual checks from version-byte compatibility. The public results above discharge them by execution on the identified original files. The link from a set of acquired address/value pairs to arbitrary native loaders also stays outside this theorem. [Ordinary handler equality](Ordinary.lean) · [Frozen writer and remaining checks](pipeline.py) · [Original-only case measurements](verification.json)

## Cost and reuse

The full 157-file product under `lean/Patchelf` grew from 37,040 to 37,076 physical Lean lines. The 144 Patchelf modules imported by Main grew from 32,495 to 32,531. Existing successful results remain covered and three formerly refused originals in the public matrix gained a realization. This is a measured coverage extension. The five proof modules contribute another 522 lines when imported together, including 384 generated lines that reconstruct or factor pinned computation. The original-case driver adds 19. The verification scripts and ledger are research artifacts. [Matched counts and kernel evidence](verification.json) · [Native compiler and import measurements](native-70ce8a2c5/README.md)

The final least-witness argument uses the pinned core library's `List.findIdx_eq` and `List.findIdx_lt_length_of_exists`. It reduced the complete least-position proof from 107 to 106 lines and introduced no new import. An equivalent minimum argument using `Nat.find_spec`, `Nat.find_min` and `Nat.find_min'` passed independently against the local 4.36.0-rc2 Mathlib checkout. Parsing the headers of Mathlib tag v4.29.1 with the product SDK found 71 Mathlib modules totaling 17,626 source lines under `Mathlib.Data.Nat.Find`, plus 84 imports across the Mathlib boundary. These are source reachability measurements. No additional Mathlib library was compiled into the product. [Compiled Mathlib comparison](MathlibLeast.lean) · [Compiler-matched source closure](library-cost.json) · [Lean header reader](Imports.lean)

## Replay

Given the matching Lean compiler, an authenticated source or native 70ce CLI prefix in `LEAN_PATH`, and the research checkout in `REPO`, run the following in this directory.

```sh
python3 replay-laws.py "$REPO" "$LEAN" "$LEAN_PATH" "$LOOSE_SOURCE" "$TIGHT_SOURCE" "$SMALL_SOURCE"
python3 public.py "$DENSE_PREFIX" "$LEAN" "$INSTALLED_LIBZSTD" "$SELECTED_ZST" public-replay.json --small "$SMALL_DIRECTORY"
python3 library-cost.py "$MATHLIB_REPO" "$LEAN" mathlib-replay.json
```

The law replay rebuilds its proof modules in a unique temporary directory and checks every declaration owned by the public proof modules plus all seven changed or introduced product declarations. All 123 audited declarations use only standard Lean axioms. The independently rebuilt native facets differed from the provisional elaboration for 75 of 584 artifacts. Final proof runs used the native facets throughout. [Source and import audit](bindings.json.gz) · [Declaration audit](declarations.txt.gz) · [Native facet ledger](native-70ce8a2c5/main.json.gz) · [Build incidents and hashes](verification.json)
