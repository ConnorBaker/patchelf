# Independent review of shared section readings

The frozen change is `998693acb83077a205102f2e49dab3a27f9e321a`, against `7f00615`. It factors the actual layout and three GrowEOF validity proofs through an ordered section-reading relation. It removes 429 physical lines across the two production files, with no relocated proof file. This review does not claim a whole-port reduction.

I independently loaded the old and rebuilt candidate modules. All 368 retained public declaration types, including universe parameters, match as structured Lean expressions. All 68 retained public definition bodies also match. Three private generated proof helpers disappear; the candidate owns 491 declarations, all using only the standard three axioms. The new relation adds proof declarations while eliminating repeated derivations. [Generated comparison](exports-review.json), [compiler extraction](Exports.lean).

The independently checked 96 source/build inputs match the exact old and candidate Git trees. The candidate's actual compiler setup records identify 26 production modules affected by the two changed sources. Their complete project import bindings match the selected sources: 1,461 comparisons, zero mismatches. The two separately compiled auxiliary checks are outside that recorded Lake graph. This audits the owner's source-reverse build; it is not another cold build. [Source pins](source-pins.json), [binding summary](bindings-summary.json), [original bindings](bindings.json.gz).

The full linked executable is byte-identical to the parent, SHA-256 `5812aec5a5bbcefe82e95e7c51d991b3d48db98e188448b90d8eb0e0cdbec9bd`. I additionally ran both binaries' normal `--set-rpath '$ORIGIN/lib' --output` commands on installed true and apt. Each pair produced identical output bytes, each output executed successfully, and independent readelf output showed the requested RUNPATH. Both inputs remained unchanged. These four commands are additional finite controls, not new universal loader or filesystem claims. [Commands and hashes](normal-cli.json).

## What the shared relation proves

`SameSectionReads` preserves the section count, section-name-table index and each ordered row's name/content. Section type follows from content. `valid` additionally requires the destination header-count equations. The existing layout and three GrowEOF functions derive this relation themselves; old public validity theorems retain exactly their earlier premises, including the fresh program-header count bound.

The strict independent probe proves that the relation can hold while a changed program-header count invalidates the destination. It also constructs overlapping sections with the same ordered name/content readings: the existing eight-field `IsValid` still holds, while `IsLoadable` fails. Those are typed IR countermodels, not claimed parsed or native ELF fixtures. Three actual GrowEOF validity consumers compile with their unchanged hypotheses. All eleven probe theorems have standard-axiom audits. [Probe](SectionScope.lean), [strict compilation and axioms](section-scope.log).

Full ByteAdmission and qualified VERDEF graph migration is coordinated with the existing proof owner on the later integrated production parent. This packet does not reuse stale proof descendants as a fresh graph. Its independent acceptance is for the frozen reduction, unchanged public types/bodies, complete production source-reverse bindings and the directly checked consumers above.

## Repeat the review

Use the pinned Lean 4.29.1 compiler, the established consistent parent build and a source-reverse candidate build. Run the parameterized checker in a fresh output directory:

```sh
python3 check.py --lean "$SDK/bin/lean" --repo "$REPO" \
  --parent "$PARENT/lean" --candidate "$CANDIDATE/lean" --out "$NEW"
LEAN_PATH="$CANDIDATE/lean/.lake/build/lib/lean" "$SDK/bin/lean" \
  -DwarningAsError=true -DmaxHeartbeats=200000 SectionScope.lean
```

The first exploratory scope driver failed on open-variable `decide`; the final driver uses closed IR examples and kernel reduction. The first binding script also expected manually compiled auxiliaries to have Lake setup files; it was corrected to report them separately. No accepted conclusion uses those failed attempts. Existing SpliceSimprocTest unused-variable warnings belong to the unchanged test source, not a new warning-free claim for every Lake target.
