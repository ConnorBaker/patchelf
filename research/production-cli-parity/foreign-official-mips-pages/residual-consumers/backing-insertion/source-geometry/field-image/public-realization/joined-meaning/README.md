# Meaning and refinement for the growing MIPS path setter

The joined file-only constructor returns the dependent result below. Its algorithm reads the original roles, computes the placement and emits one file. On success, only that byte array is returned at runtime. The two proof components concern the same emitted byte array. [Public signature and semantic contract](meaning.patch) · [Source evidence retained at its producer](../carried-source-reads/candidate.patch) · [Source-qualified REL version bound](../../version-forward/rel-demand/README.md)

```lean
Except String {out //
  setClassPath src raw true none page false = .ok out ∧
  GrowthMeaning src raw out}
```

`GrowthMeaning` depends on the original file, the counted request and the resulting file. An original ordered list of references must be observed successfully. The two final visible string readers apply the requested path/tag change to that list, ending the new visible spelling at the first NUL. The loader-role and relocation relations, together with common successful object and version observations, preserve the other enrolled meanings. Separately, the package editor promises `CountedPathStorage raw out`: each named, type-checked, linked active path ordinal must select exactly the raw operand and its final terminator, including any embedded NUL and subsequent bytes. Placement page size and the selected writer occur only in the refinement. The old `FileMeaning` type remains definitionally equal to that conjunction. Access to the result never needs a layout plan.

On each of the free and occupied executables, consider the witnessed output for the counted X request. Changing only the initial G of its nonallocated .comment producer string to g produces another file. A finite Lean reader returns a proof of the same entire `GrowthMeaning` on both new files. The production equation and byte inequality prove the same setter cannot have returned the alternate. The changed offsets are 65,612 in the 71,420-byte output and 131,148 in the 136,956-byte output. This distinguishes observational equivalence from byte-for-byte refinement. The enrolled observations deliberately leave the spelling in .comment unconstrained. [Typed discriminator](MeaningCases.lean)

The shared-source change and the REL symbol-demand change compose on the actual caller. A fresh comparison instantiates the existing `file_eq` and `path_eq` proofs against the wider REL predecessor. These are equalities of complete successful and failed results for all inputs. The public constructor accepts the two original executable geometries on ordinary and counted X/Y edits, plus the two provider DSOs with real REL, nonidentity path scrubbing and the same ordinary outputs. Additional positive controls select REL symbol ordinals 2 and 9. An earlier slot strategy handles the two identity edits outside the growing domain. [All-input proof](../carried-source-reads/Equal.lean) · [Original and resulting provider hashes](../../version-forward/rel-demand/controls.json)

| Proof root | Project modules | Physical Lean lines | Direct project imports |
| --- | ---: | ---: | ---: |
| Historical 678 production class caller | 53 | 19,471 | 112 |
| Historical field-image class caller | 53 | 19,556 | 112 |
| File-only result before REL support | 146 | 25,720 | 269 |
| Wider REL file-only result | 147 | 25,781 | 270 |
| Joined meaning and production refinement | 147 | 25,769 | 270 |

The carried source results remove 20 lines from the wider file-only caller, and naming the two semantic components and preserving its compatible type adds eight. The comparison proof and finite control read additional files outside the public cone. The REL-to-shared-source comparison uses the same source for the retained readers, lower allocator, and selected setter on each side. The independent selected-production comparison still needs its own outer and allocator refinement. [Changed source, artifact and direct-import bindings](changed.json)

Run `field-image/replay.py --joined-meaning --sdk SDK --base ORIGINAL678` for a fresh parent replay, or `version-forward/rel-demand/replay.py --joined-meaning --sdk SDK --prepared FIELD_IMAGE` on the already prepared historical public tier. Both forms use automatically removed upper build directories.
