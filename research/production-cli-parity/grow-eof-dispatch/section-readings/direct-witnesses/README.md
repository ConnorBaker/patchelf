# Use the shared section-reading witness directly

Unselected product `aee70122c605ab5dbb158f0c1141efcc46315f7b` is a one-file successor of `87a36c086`. It removes the three families of fourteen branch-specific `SameSectionReads` projections from `GrowEOF`. The shared branch witnesses and generic reader theorems already serve the actual validity, loadability and encoder consumers. No executable declaration changes and no new Lean module or import is introduced.

The full product diff deletes 93 physical/nonblank lines, including the three now-unnecessary local variable sections. `GrowEOF` shrinks from 3,033 to 2,940 lines. The ordinary Main closure stays at 144 modules and 337 direct edges, shrinking from 33,470 to 33,377 physical lines. The historical public union stays at 315 modules/658 edges, shrinking from 42,650/38,578 physical/nonblank to 42,557/38,485. The complete ThreeCommands root remains 276 modules/589 edges and shrinks from 40,456 to 40,363 physical lines. There is zero new live proof/helper source; no generated declaration family replaces the removed code.

## Deliberate proof API migration

Forty-two public specialized names and twenty-four simp registrations disappear. This is not a claim of exact old API compatibility. The public inventory across GrowEOF and LayoutEngine changes from 475 to 433 constants; every remaining fully printed type, named binder list and simp membership is identical. The historical 97-statement acceptance source fails on precisely the 42 old names. `Acceptance.lean.gz` migrates those 42 proof applications, preserving every statement:

```lean
-- Before: growEOFWithFreshPtLoad_dynamic none e
-- After:
(growEOFWithFreshPtLoad_sectionReads none e).dynamic
```

An implicit `by simp` proof of the corresponding branch DYNAMIC equality succeeds before the edit and fails afterward. `SimpAfter.lean` demonstrates the explicit shared-witness proof. LayoutEngine's fourteen compatibility projections remain; two historical MaskedContent sources still use them. The earlier section-readings audit already compared and rejected parser-notation generation because it emitted macro/parser C and IR. This candidate instead retires unused spellings. Preserving all 42 old spellings with explicit projections would reinstate the deleted source; moving them into a compatibility module would not reduce the retained union.

A scan of the current tracked research Lean files and all seven tracked `.lean.gz` sources found no explicit reference to the removed names except the archived acceptance test. Explicit searches do not prove absence of implicit simp dependencies: those were checked by recompilation below.

## Verification and limits

All 170 original historical external proof/control sources compile without edits. The full 158-node source reverse within the 315 graph contains 25 product and 133 external nodes; all 170 external nodes were rebuilt, so 195 nodes were freshly elaborated and 120 authenticated parent nodes were reused. Fifteen additional product proof/test modules cover the complete 36-node tracked-product source reverse, including the library umbrella, ByteRoundtrip, OpAdapterPreservation, OpToElfFactor and legacy simproc tests. The simproc self-test uses its pre-existing normal warning setting; the other added clients use warnings as errors. Total checked union: 330 modules/47,419 physical/42,923 nonblank/741 direct edges, with 210 fresh nodes and 120 reused nodes.

Every actual direct dependency was re-elected with `lean --deps`. Source, public/private/server interfaces and IR were hashed. All 315 IR facets match the frozen 87a public graph byte for byte. Nine public endpoint kernels pass; the migrated 97-statement test, explicit simp replacement, independent SectionScope and Ordinals clients also pass the kernel. Fifty existing literal VM invocations match their output bytes, diagnostics and sentinel results. There is no new native build or native-suite claim here. The source/usefulness assumptions and requested/retained observations of those callers are unchanged.

The first caller build stopped because this disposable tree lacked the source `version` include. Its exact failure log is retained. Restoring the canonical 87a `version` input allowed the same source build to pass; no Lean source correction was needed.

The compile parent is the source-identical 87a graph authenticated by `25e986b828ec51c0fc739d3e4df42375dd7624c7`, at the located-provider/early-exclusion/path-operand/dispatch parent ledger. Some freshly compiled parent interfaces differ from earlier native-origin artifacts. They were accepted only with their complete actual transitive source/import bindings, not by assuming equal sources imply equal artifacts.

`bindings.json.gz` is the complete 315 graph; `whole-bindings.json.gz` includes the fifteen additional product clients. Costs include every imported proof in the stated roots. Tests, migration/failure controls and replay scripts are separate evidence; no production retirement is credited to discarding them. Whole ELF/loader coverage and global concision remain open.

## Replay

Extract this directory, make the product/source and research commits reachable, and run:

```sh
python3 replay.py --repo REPO --sdk-bin LEAN_4_29_1_BIN --parent AUTHENTICATED_87A_PARENT
```

The parent must supply the 145 source/facet sets matching `lower-parent.json.gz`; all are checked before reuse. It may be the matching full compiler graph. The script recovers the historical sources from immutable Git inputs, rebuilds the actual changed reverse, migrates the archived acceptance source, verifies all 315 direct bindings, checks the endpoint kernels and replays the literal controls in one automatically removed temporary directory. It does not depend on the author's scratch paths and does not run a native compiler. The SDK executables are pinned in `inputs.json`.

The preliminary commentary inherited an older 81-statement census. Counting the actual current acceptance source gives 97 examples before and after migration; the sealed figures above use that measured count.
