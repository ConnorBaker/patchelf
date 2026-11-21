# Commuting the four-tag ELF reader with retagging

Use the ordinary lawful-monad bind/map laws for the one list traversal step. On f400bea0, this preserves the exact `SharedAction.read_setPathRefs` statement and reduces its 55-module project cone by five physical lines. The statement equates the complete `Except String` result for every pool and row array, in either mode. The new private fusion lemma works for any lawful monad. There are no product changes or added imports. [Direct substitution](core.patch)

| Proof | TagLaw lines | Public cone lines | TagLaw.olean bytes | SharedAction.olean bytes |
|---|---:|---:|---:|---:|
| Recorded proof | 44 | 19,328 | 186,384 | 8,464 |
| Core bind/map laws | 39 | 19,323 | 182,576 | 8,464 |
| Core laws plus explicit enumeration of both old and new tags | 36 | 19,320 | 235,472 | 8,464 |

The 39-line version preserves the original tag-by-tag read proof and removes the explicit case analysis on the current and remaining `Except` computations. At the list cons, `bind_map_left` brings the input transformation inside bind, and `map_bind` brings the output transformation inside bind. After congruence on that same action, only the current optional result needs a case split. A failing read short-circuits at the original position. Mapping to an array uses `List.filterMapM_toArray` and `Functor.map_map`. The imported module roster and order, the three audited axioms, and the public SharedAction.olean hash agree across all variants. [Exact counts and hashes](counts.json)

Lean 4.29.1's Init/Data/Array/Monadic.lean supplies the array/list bridge. Its `Array.filterMapM_congr` needs equal input arrays; here retagging can change the first row from 15 to 29. The iterator fusion rules `IterM.toList_filterMapM_map` and `IterM.toList_mapM_filterMapM` in Init/Data/Iterators/Lemmas/Combinators/Monadic/FilterMap.lean have an iterator input, finiteness and monad-attachment hypotheses. The existing list reader would require conversion to and from that iterator. The measured core version uses only the list cons rule, the two bind laws and the existing array bridge. A source search in the local Lean tree at 84c7f508f9 and Mathlib at 25af27fb70 found no direct list/array theorem with the full fusion signature. Those trees were inspected only; all compile and kernel comparisons use 4.29.1.

Seven inputs exercise both modes. They cover raw FF, duplicate tags, unknown-tag skipping, a retained empty spelling, a missing terminator and invalid offsets before and after the path. In particular an invalid DT_AUXILIARY offset is ignored by `refStrings`. The separate nine-tag `pathRoleStrings` tests that tag and allows a missing lookup specifically for path tags. This theorem concerns the actual four-tag reader. [Executable cases](Controls.lean) · [Observed returns](cases.txt)

Replay takes the existing f400 production library and its bindings.json.gz. It verifies the 53 parent sources and facets, reconstructs three proof choices from pinned Git sources, strictly compiles the two leaves for each, checks the public kernel and reruns the cases. It removes its temporary outputs.

```sh
python3 replay.py /path/to/lean-4.29.1 /path/to/f400/lib /path/to/f400/bindings.json.gz
```
