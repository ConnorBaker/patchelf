# Ordered counted i386 RELATIVE execution

The executable model reads each current little-endian 32-bit site word, adds the fixed bias modulo 2^32, then writes four bytes back. It follows the counted glibc i386 RELATIVE prefix in its decoded order. The second read therefore includes any preceding overlapping store. This is a model of that phase, not a general ELF relocation-composition rule.

[OrderedRelative.lean](OrderedRelative.lean) uses the standard library's `StateM` and `List.mapM`, available through `Init`. `run_eq_simple` proves equality to the six-line direct recursive evaluator. The stateful action and list traversal take seven definition lines; the direct recursion takes six, and their comparison costs nine theorem lines. This small comparison does not establish a whole-program concision or speed advantage.

| Result | Contract |
| --- | --- |
| `run_agree` | Equal initial bytes on all selected four-byte windows and an additional requested projection imply identical consulted operands and final projected bytes. |
| `run_of_observation` | Equal **ordered** `(site, initial32word)` observations imply equal operand traces and final words at those sites. Little-endian word injectivity recovers byte equality, including partial overlaps. |
| `phase_of_memory` | The finite executable representative agrees with any memory realizing the elected initial words, provided its source-only overlap-consistency check succeeds. |
| `interpret_congr` | Equal observations elected by the actual frozen production reader yield equal executable phase observations. |

None of these laws requires disjoint relocation sites. Reversing the sites is outside their hypotheses. The actual carry witness produces different final bytes for orders `[0,1]` and `[1,0]` with the same initial eight bytes and fixed bias.

## Actual source interpretation

[SourcePhase.lean](SourcePhase.lean) imports the real `ClassPlacement.runtimeRelocations`. It selects the main REL role, its declared counted prefix, actual row offsets and production `relativeAddends`; it checks i386/little-endian encoding and that every counted row is RELATIVE. It then checks that overlapping initial windows have a consistent finite representative. These are source checks, not future target or loader-success premises.

The frozen reader is production candidate `71a410469e326fa937723886ff84e52edc993b0b`. Its initial words use ordered Linux 4 KiB LOAD-page contributions, including zero fill. The six exact imported production source files are compressed in [reader-source.tar.xz](reader-source.tar.xz), pinned individually in [reader-source.json](reader-source.json), and rebuilt by the replay. They are reused source, not newly authored or retired code. This preserves reproducibility without relying on a temporary build directory.

The earlier nominal unique-LOAD reader `5fc065bf` also matched these 36 cases. Subsequent page-overlay counterexamples showed that success did not establish its general mapping adequacy. The final adapter uses the corrected reader; the ordered execution theorem is independent of that initial-image policy.

[Controls.lean](Controls.lean) checks all 36 pinned guest traces by kernel reduction. They cover repeated aligned sites, two-byte overlaps, a two-file-byte/two-BSS-byte word, and order-dependent carry. [ObserveMain.lean](ObserveMain.lean) independently elects the sites and initial words from each actual source/edited ELF, then compares the model's consulted and final words with those same guest traces. This adds no native rerun: the native executions and their limits remain in the [parent evidence](../README.md).

## Scope and cost

The general memory proof assumes a common address domain, fixed bias, successful accesses and no intervening external stores. Object-relative site coordinates correspond to the loaded address after applying that common bias. Other loader phases, RELR execution, symbols, concurrent changes, non-i386 ABIs and arbitrary page sizes need their own interpretation. Preserving initial-word observations is sufficient here, not a claim that every observable-equivalent relocation must preserve every word.

The core has 149 physical lines. The source adapter and representative laws add 39 and 23; the actual-file driver has 9. The compiler-derived project cone is 9 modules/2,312 physical lines for `PhaseLaw`, and 9/2,298 for the driver, including all six reused production files. [Generated counts and exact import members](source-cost.json) distinguish these roots. The existing production imports also include external `Std.Tactic.BVDecide`; the new model itself imports only `Init`. No mathlib or native decision axiom is added. [Audit.lean](Audit.lean) checks all nine public theorem dependencies against the standard axiom set.

The 112-line kernel controls, audit, Python replay and compressed source capsule are additional maintained evidence. No production implementation is replaced, no declarations or imports are retired, and no large-input runtime result is claimed.

## Replay

Generate the parent ordered fixtures first with its published cross tools and QEMU invocation. Then use the same Lean 4.29.1 SDK:

```sh
python3 replay.py --lean "$LEAN" --traces ../traces.json \
  --files-root "$GENERATED_ORDERED_FIXTURES" --out "$FRESH_OUTPUT"
```

The output directory must be new. The replay rehashes and rebuilds the complete six-file production reader closure, the model, laws, kernel controls and audit, then runs all 36 actual-file checks. It matches files by their pinned SHA256, so source/output names and directories can change. The new receipt records commands, source hashes, SDK hash and actual elected/consulted/final words. It does not turn these finite controls into a proof of the external glibc C implementation or universal loader adequacy.
