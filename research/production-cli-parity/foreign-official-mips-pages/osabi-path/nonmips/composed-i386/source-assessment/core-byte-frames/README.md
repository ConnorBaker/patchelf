# Core array indexing at the actual pathless i386 row insertion proof

The same `I386Insertion.appended_install` theorem compiles with 24 fewer physical lines in its complete project source graph. It covers an admitted 32-bit row, the two actual `Format.put` field updates and the singleton `installMoves` step through the fresh `Format.rows` result. Only the proofs of `copy_frame` and `splice_byte` change. All declarations, hypotheses, proof clients, imports and executable definitions are preserved. No public command or new placement policy is established here. [Exact two proof edits](candidate.patch)

Lean already gives the complete optional-indexing equations for an appended array and a clipped array extract. Rewriting the selected byte array to its `.data` representation puts those equations directly on the index used by `Format.read`. In particular, the out-of-bounds case returns `none`; equality of only the in-bounds bytes would require a separate output-size argument. The existing `copySlice_eq_append` step already opens the actual copy, and the original `read_shift` already uses `List.forIn'_congr` to relate the two scalar reader loops. The reduction is in the byte proof below that loop. A loop WP would still need the same pointwise byte equation for the loop step. [Array lookup at append](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/lean/Init/Data/Array/Lemmas.lean#L1851) [Array lookup at extract](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/lean/Init/Data/Array/Lemmas.lean#L2837) [ByteArray representation and copy](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/lean/Init/Data/ByteArray/Lemmas.lean#L267) [Loop invariant interface](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/lean/Std/Do/Triple/SpecLemmas.lean#L677)

The test uses Lean 4.29.1, commit f72c35b3. Both `Array.getElem?_append` and `Array.getElem?_extract` also occur in the separately inspected 4.36.0-rc2 tree, at lines 1864 and 2849 respectively. Only 4.29.1 was used to elaborate and kernel-check these ELF proofs. No Mathlib, Batteries or Std.Do imports were added. [Compared SDK source](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/lean/Init/Data/Array/Lemmas.lean#L1864)

| Measure | Original | Core array proof |
|---|---:|---:|
| InstallReader physical lines | 123 | 99 |
| Five research modules | 555 | 531 |
| Complete AppendWrite cone, including seven production modules | 3,020 | 2,996 |
| Project modules / direct project import edges | 12 / 13 | 12 / 13 |
| InstallReader.olean bytes | 652,600 | 775,592 |

The elaborated proof object costs 122,992 additional bytes. Both consumers were rebuilt from their unchanged source. The candidate kernel check for AppendWrite passed, and its printed `appended_install` axioms are propext, Classical.choice and Quot.sound. No native build was run. [Both source/artifact/import inventories](bindings.json.gz)

The original five theorem sources and their accepted reader controls are archived at [append-row, commit 4c4ae8dee](../append-row/README.md). Run `python3 replay.py --source FIVE_SOURCE_AND_FACET_DIR --product MERGED_391_SOURCE_AND_FACET_DIR --sdk LEAN_4_29_1_BIN`. The script authenticates the twelve baseline source and artifact pairs, applies the two-proof delta in a temporary directory, rebuilds the three affected modules, verifies every selected direct project edge and runs the kernel checker. [Replay](replay.py)

The first portable invocation rebuilt and rehashed the selected proof graph, then leanchecker could not start its child lean because the SDK was absent from PATH. The corrected wrapper prepends the selected SDK, and the full fresh replay including the child checker passed.
