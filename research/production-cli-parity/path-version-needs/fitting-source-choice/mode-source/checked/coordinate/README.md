# Dynamic row selection on every input

For every array of dynamic rows, numeric tag and both diagnostic strings, 5df9b2da returns the same Except value as 2e1ce7d0. When there is one matching occurrence it returns that row’s value. With zero or multiple matches, including repeated equal rows, it returns the original role-specific error. The proof uses the original index-based coordinate theorem from 198b29cb as comparison evidence. The selected projected-row proof has 21 physical lines and imports only FitRows. [Selected proof](FitSelectors.lean) · [Kernel receipts](replay.log)

The two products export the same Lean name. The replay extracts each complete definition from its commit and typechecks an equality to the other definition with the actual imported public constant on each side. It checks the selected projection separately on the new product. Supply the original and candidate compiler import trees and the pinned SDK with `./verify PREDECESSOR_IMPORTS CANDIDATE_IMPORTS SDK NEW_OUTPUT`. [Source extraction](project.py) · [All-input comparison](equivalence.lean.inc) · [Original endpoint](AtBefore.lean) · [Candidate endpoint](AtAfter.lean)

A second checked proof applies the existing list-based StoredRunpath.uniqueValue_filter_paths theorem to the identical selector interface, including its Boolean predicate conversion and the role-specific diagnostic. Both proof choices use the same production definition and retain the generic ordered filter law used by the import and version readers. [Alternate selector](list/FitSelectors.lean) · [Array/list bridge](list/StoredCoordinate.lean)

| Endpoint | 2e1 modules / lines | Direct array proof on 5df9b2da | Existing list theorem on 5df9b2da |
|---|---:|---:|---:|
| FitSelectors | 25 / 5,869 | 25 / 5,833 | 28 / 6,167 |
| ModeOutcome | 164 / 33,569 | 164 / 33,533 | 167 / 33,867 |
| LiteralPublication | 208 / 40,511 | 208 / 40,475 | 209 / 40,498 |

These source counts apply the measured substitutions to the compiler-resolved original graphs. ClassPlacement gains one line. The former 58-line FitSelectors becomes 21 lines. The list alternative uses 22 lines in FitSelectors plus 22 in StoredCoordinate. Its extra product imports total 311 lines across ClassNeeded (181) and StoredRunpathRemoval (130). Both product modules are already in LiteralPublication’s graph. Comparison and replay sources are outside the selected caller.
