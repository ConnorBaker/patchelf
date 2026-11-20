# Growing SET from an original ELF image

This result proves candidate-model-conditional soundness of the ordinary growing RUNPATH edit on a bounded ELF64 AArch64 family. The executable qualifier reads the original file and a projection of one proposed placement. Among its conditions, it explicitly tests whether the complete modeled normalized meaning and dynamic policies equal the requested outcome. The stronger theorem deriving those equalities from independent source requirements remains open. The theorem reaches the ordinary `runFlags` / `flagFile` command. It derives the actual registered path and symbol meanings of the raw encoding and the restored output, preserves version and object values and relocation records, and reads the entire source application gap back at its original file coordinates. See [the theorem](source/GrowingPublic.lean), [the source and proposed-window reads](source/Reading.lean) and the product implementation at 6e384fd4.

The file returned by the pure setter and the file ultimately published can differ. For this placement family the ordinary multiple-path writer selects a fresh typed layout. The encoder starts its body with zeros. The publication step copies the old application gap back into its original coordinates. Two source files with distinct gap bytes share the same raw body but reach distinct published results. The theorem proves both satisfy the requested path meaning. Its last equation protects bytes separately observed by the application.

## Model-conditional applicability

`SourceAdmission.command` takes four named resources. The `sourceAdmission` function computes them from the source bytes and request. The qualifier can refuse.

* `layout` reads the actual source ELF and separately elects its named and mapped DYNAMIC declarations. It requires a changed plain-text single RUNPATH, a source with no active cache, the relevant original exclusive interval, one application gap, and the geometry of the computed fixed-origin program-table placement. It checks the model's bounds, LOAD coverage, header separation, program payloads and restoration windows. One original byte in that gap distinguishes this candidate from the preceding ordinary alternative. These are sufficient construction and branch-selection resources.
* `namesAndVersions` uses each proposed section's actual encoded payload and the model's checked byte origins. It derives the runtime hash and relocation symbol counts, records the requested tag and text in each observed context, and compares ordered retained dynamic policies. The linked GNU version-need table and each context's mapped VERNEED, VERSYM and actual relocation-selected symbol are read separately. Single-origin mapped reads, equal demanded version bytes, and equal projected declarations are sufficient here. The string table may move. A counted zero-length mapped symbol read uses the actual successful empty-byte behavior.
* `objects` enrolls the nominal symbol-table members, the data each original file and mapped image supplies to them, and each candidate's typed physical windows. The selected ELF files have two regular file-backed object reads, zero structured markers and zero additional runtime object reads in each observed context. File positions and virtual addresses may change. The 32-byte local ABI-tag object moves from 632 to 197232. Its table identity, symbol ordinal and declared and mapped data are preserved. Both original and emitted object comparisons succeed.
* `relocationTables` checks original and modeled active DYNAMIC tables, retained relocation-coordinate tags, table bounds in the original and typed output, alignment, and every byte in the selected records. The sources contain both RELA and JMPREL. This proof uses the actual ELF64 direct reader. The i386 implicit-addend branch remains a separate family.

The role qualifier compares the complete modeled normalized path meaning with the requested meaning and separately compares the modeled policy list. The version checker compares proposed windows with original demanded bytes and selected names. The object checker also compares whole modeled object values. The relocation checker compares selected modeled coordinate tags and table payloads with their source equivalents. These comparisons are candidate-specific predictions. Their executable checks use original reads, typed section contents and proposed file windows. Neither `runFlags`, the future target reader, a future writer result, nor the writer's weakest precondition is used as a source eligibility check. The conclusion includes the successful real observers applied to both future byte arrays. The public IO equation includes the file read, output publication and warning, for both debug settings. External IO failure policy remains that of the original command.

## Results

The request is `/lib/` followed by 200 ASCII `z` bytes. Inputs 0, 1, 2, 3 and 6 enroll on 6e384fd4. On all five, the complete certified output equals both actual native publications with debug disabled and enabled. Inputs 0 and 1 retain [3612,64792), input 2 retains [2868,64848). Each has five independent page sizes with two contexts apiece. The original imported-version observations include two providers and the requested relocation symbol occurrences total 20, 20 and 13 per context. The native executable SHA-256 is `4ff4f6deb95deffe99dd5e3d5cd4e8833e4d472cf24da41bcea1e091230b199c`. [Admission](logs/public-cases) · [All sixteen native commands](logs/native.json) · [Per-context reads](logs/ReadCases.run).

Inputs 4, 5 and 7 are outside this source theorem. Their diagnostics identify a missing exclusive interval, an additional program owner, and a changed byte beyond a named NOTE's end, respectively. The same ordinary executable succeeds on all three. In cases 5 and 7 it publishes an alternate placement. The older raw chooser b33f57b1 also covered input 4.

Six single-byte interventions per original distinguish independent observations. Changing the selected GNU version halfword rejects the version comparison. Changing the JMPREL addend rejects the relocation comparison. Changing a byte of `_IO_stdin_used` rejects the object comparison, while its next byte leaves all registered comparisons equal. An ABI-tag byte has both an object and a program payload owner. Changing only a gap byte passes every tested `PathOccurrences.check` condition while violating the file-window observation. The interventions are diagnostic controls applied after publication, independent of source enrollment. [Checker](controls/Adverse.lean) · [Generator](controls/intervene.py) · [Results](logs/Adverse.complete).

## Library use and cost

The proof of the actual restoration uses Lean's `ByteArray.copySlice_eq_append` and `ByteArray.extract_append_extract`. The OS payload check uses `Array.beq_toList` and `List.cons_beq_cons`. Section coverage uses `Nat.fold_eq_finRange_foldl` with `List.foldlRecOn`. The `CountedProof` caller's derived `LawfulBEq` turns the Boolean check on `PathNameMeaning` into equality. All of these are consumed by the public proof. The selected dependency graph contains Lean and Std, the CLI library, and project modules. It adds no Mathlib dependency.

| Matched stage | Modules | Physical lines | Nonblank |
|---|---:|---:|---:|
| Earlier conditional normal proof, reconstructed from 7943f282 and 6e bindings | 271 | 43,900 | 39,735 |
| Same conditional normal proof, narrowed imports | 164 | 37,066 | 33,432 |
| Plus original-only names and versions | 222 | 40,535 | 36,593 |
| Plus initial objects | 235 | 41,269 | 37,251 |
| Model-conditional public command including relocations | 241 | 41,704 | 37,661 |

The 2,196-physical-line reduction from the previous conditional caller comes from removing unused proof dependencies while keeping the same executable. Completing the source-derived observations adds 4,638 physical lines to the narrower conditional caller. Absolute size remains an architecture issue. Diagnostics and comparison programs are accounted separately in the graph. The last row counts reachable product, research and Cli source once per module.

The earlier fitting proof and this growing proof share the literal request and IO publication definitions. The old fitting proof recompiles with its statement and body intact. `ContractComparison.lean` checks definitional equality of both contracts and of the old and current `core` source-enrollment function on all inputs. The first attempt to *jointly* import both callers after adding symbol counts revealed two copies of the hash-refinement declarations. A two-import forwarding module makes both consumers use `CountReplay`. Thirteen historical proof clients were rebuilt against it. [Shared contract](source/LiteralContract.lean) · [Fit caller](comparison/LiteralPublication.lean) · [Both public commands](comparison/BothCommand.lean) · [Rebuilt consumers](logs/shared-hash-reverse).

## Reproduction

The checked product is Git 6e384fd4bc89aa33ae42030670bc9ea61e4dc802 and the Lean SDK is 4.29.1. `sources.json.gz` pins source, direct imports, compiler facets and SDK inputs. Bounded source files with existing durable blobs in b33f57b1 or 40ef6da3 are materialized from Git. The remaining proof files are included in this directory.

```sh
python3 replay.py "$repo" "$frozenProductFacets" "$cliLibrary" "$leanSdk" "$work" GrowingPublic PublicCases ContractComparison
python3 check-controls.py "$repo" "$leanSdk" "$work" "$frozenPatchelf"
```

The optional comparator `comparison/compare.py` takes the original 6e proof donor with its source/library, the verified workspace, the SDK and a separate comparison workspace. It rebuilds the thirteen dependent fitting modules, imports both commands together and invokes the kernel checker. The primary command replay requires no historical compiled proof donor.

The matched source-blob comparison finds 187 shared blobs (39,014 physical lines), 54 new-cone-only blobs (2,690), and 84 old-cone-only blobs (4,886). The final independent replay recompiled all 134 proof modules across three roots or verified their already-recompiled dependency fingerprints, checked all 243 project/library bindings, ran the kernel checkers, reproduced eight enrollments, sixteen native runs and eighteen single-byte interventions. [Exact costs](costs.json) · [Source accounting](comparison/unique.json) · [Clean verification](logs/clean.full) · [Portable controls](logs/controls-portable.final).

The first portable intervention run counted physical output lines. Lean's pretty-printer wraps long filenames. The final harness reads the six Boolean comparisons and the baseline comparison independently of line wrapping. The first run also hard-coded one input's VERSYM before-value; the third input selected a different ordinal spelling. The final generator selects the actual symbol row and obtains a different version halfword for each original.
