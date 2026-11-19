# An ordinary placement value for checked ELF path insertion

Two constructors choose the same ELF64 source roles, compute the same aligned DYNAMIC and string-pool placement, and derive the same scalar requests. They then emit the program headers differently. The shared operation now returns `Except String GapPlacement`. The scalar constructor and typed scheduler bind that result directly. The typed scheduler still encodes whole program-header rows, and the scalar writer still emits its ordered word assignments. Both existing public entry points interpret the bytes they emit. [Placement and scalar construction](sources/GapInsertion.lean) · [Typed schedule](sources/TypedGapInsertion.lean) · [Exact source patch](placement.patch)

The record holds the roles, coordinates, DYNAMIC rows, string pool and scalar writes selected by this placement policy. A caller's requested ordered path meaning and retained observations remain in the public effect. One cloned fixture changes a single byte in the elected 64-byte read. Its complete placement value compares equal to the original. The two source reads differ, and interpreting each emitted ELF reproduces its own source read. The check elects the watch from each source and uses the actual Boundary and context readers on both sides. [Executable distinction](controls/PlacementChallenge.lean)

The useful-source theorem and qualifier in the 313-module parent are part of the comparison. Four literal source certificates exercise both path modes with empty and nonempty text. The checked CLI computes the target bytes for each certificate. Six additional invocations of the ordinary scalar and typed CLIs compare insertion, round trips and rejection against the parent’s exact output hashes and error text. A separate all-input proof links the scalar and typed computations and both public realization and round-trip functions to their earlier source definitions, including their returned evidence and errors. The control imports the candidate modules and mechanically reproduces the earlier function bodies under fresh names. Its 281 lines and axiom audit belong to the research evidence. [Parent proof and qualifier](../useful-public-insertion/) · [All-input equivalence](controls/DirectOrdinaryComparison.lean) · [Old declaration hashes](evidence/archived-body-pins.json)

The source inventory charges the primary writers and the existing historical comparison separately. Sharing the two constructor prefixes removes 35 physical lines and 38 nonblank lines across the runtime pair. Maintaining the earlier control adds 17 physical lines and 16 nonblank lines to its proof file. Its proof transports the monadic continuation through four singleton tests and a conditional. Three other existing proof files keep their previous lengths. The public source-acceptance proof consumes the same resource hypotheses through the shared value. [Historical comparator](sources/SharingEquivalence.lean) · [Source success](sources/GapInsertionSuccess.lean) · [Typed payload evidence](sources/NamedPayloadSchedule.lean)

| Source scope | Prior physical / nonblank | Candidate physical / nonblank |
| --- | ---: | ---: |
| Complete 313-module source catalogue | 27,337 / 25,166 | 27,319 / 25,144 |
| Public useful-source theorem dependencies including the theorem | 25,041 / 22,989 | 25,006 / 22,951 |
| Literal witness CLI dependencies including the CLI | 25,534 / 23,446 | 25,499 / 23,408 |
| Typed insertion CLI dependencies including the CLI | 13,402 / 12,042 | 13,367 / 12,004 |
| Scalar insertion CLI dependencies including the CLI | 13,270 / 11,921 | 13,289 / 11,937 |

The scalar-only cone grows because it now owns the shared representation. The complete comparison saves 18 physical lines and 22 nonblank lines. These figures count imported Lean source, including erased proofs. The accompanying diagnostic and replay files are additional research material. The comparison makes no elapsed-time or executable-size claim. [Generated scope counts and compilation evidence](evidence/review.json)

The source-reverse build covers all 149 affected modules. It rebuilt 135 after the final parent sealed and reused 14 ordinary-value preflight builds after matching their complete transitive source and artifact bindings. The other 164 modules have unchanged transitive sources in the independently sealed parent. The 2,069 declarations owned by the affected modules passed the standard axiom audit. All 14 legal joint import groups compiled. The binding ledger checks 28,318 project compilation dependencies. [Build evidence](evidence/review.json) · [Complete binding ledger](evidence/compilation-bindings.json.gz) · [Clean-copy replay](evidence/replay.json)

A direct reflexivity proof of the historical comparison left unmatched selector branches. Unrestricted proof search then generated stronger, false subgoals or exhausted the pinned heartbeat budget. The accepted proof rewrites only the four tests and the final conditional. The rejected inputs remain reconstructible from the recorded source differences. [Rejected attempts](evidence/rejected-attempts.json) · [Source differences](evidence/rejected-source-deltas.json.gz)

## Reproduction

Use the extracted final source bundle from the adjacent useful-public-insertion package, the pinned Lean 4.36.0-rc2 SDK, and its matching mathlib checkout. The assembler checks every source in the parent, checks all changed source hashes, and writes a new bundle under an existing output directory. The parent manifest hash is recorded in the transition. [Parent package](../useful-public-insertion/) · [Source transition](transition.json)

```sh
variant_bundle=$(python3 assemble.py "$parent_bundle" "$output_parent")
python3 "$variant_bundle/build.py" --lake "$lake" --mathlib "$mathlib" --jobs 2
```

The fresh builder prints the completed build directory. Supply it as `variant_build` below. The checker matches every source and compiled module against this build, audits every declaration in the all-input comparison, creates its own distinct inputs and targets under a new output directory, and runs the four literal source witnesses through their actual checked entry point. It prints the verification report path.

```sh
python3 check.py --parent-bundle "$parent_bundle" --bundle "$variant_bundle" \
  --build "$variant_build" --mathlib "$mathlib" --lake "$lake" \
  --input "$parent_bundle/original-no-spare.elf" --output-parent "$output_parent"
```
