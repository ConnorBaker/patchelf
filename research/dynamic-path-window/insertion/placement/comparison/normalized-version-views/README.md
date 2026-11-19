# Version meanings and physical uses

The fork compares the ordered denotations of independently decoded GNU version-need records and retains both lists of physical records. Version filenames, revision, auxiliary names, hashes, flags and version indices remain observable. Occurrence order and duplicate records remain observable. The ELF writer can then discharge an operation-specific obligation for both sets of string uses and physical row coordinates. GNU version-definition capture already computes both views and checks their meanings. Its mapped-section selection rule continues to require a shared start. [Need reader](normalized/SharedVersionFormat.lean) · [Image](normalized/SharedDocument.lean) · [Reader laws](diagnostics/VersionMeaningComparison.lean)

The actual source decoder reads the tables at both windows once. The old runtime projection still supplies the public path and dependency observations. The section records supply additional addresses and string indices to the process frame, physical support inventory and path cleanup. The source-origin theorem covers each recorded use. [Boundary](normalized/DirectBoundary.lean) · [Storage](normalized/PathStorage.lean) · [Pool origins](normalized/PoolUseOrigins.lean)

The existing named insertion and round trip produce byte-identical results for the old ordinary case and the old present-definition case in the paired experiment. They also succeed on two additional sources with the same version requirements in distinct physical tables. A section-only change to an auxiliary flag produces a version disagreement. The public commands execute the existing source and target readers, watch and certifier. The theorem in the comparison recovers both original raw views on every formerly successful joint Need decode. The whole-operation comparisons are finite. [Caller results](evidence/caller-replay.json) · [Comparison audit](evidence/reader-comparison.json)

In the cleanup control the runtime record uses string index 89 and the separate section record uses index 92. Both spell V1. The selected old path also uses 92. Omitting just the section use from the cleanup inventory changes file byte 1820 from V to X in the actual seed and in the newly constructed pool. The target reader detects version disagreement. Including the section use preserves V. A source with two partial LOADs of 8 and 24 bytes satisfies the existing per-byte section coherence relation, while the original RX LOAD uniquely owns the complete runtime header. The existing DirectOperation.runPath then succeeds under its full PathEffect. The one-LOAD allocated split source fails precisely the source and target section-coherence checks. A separate nonallocated split control succeeds. These are synthetic reader and transformation controls. Native loader behavior was not measured. [Ablated live-input code](ablation/PathStorage.lean) · [Caller results](evidence/caller-replay.json)

Across the selected optional212 comparison, seven existing files changed. The whole selected source grows from 20,710 to 20,718 physical lines and from 18,927 to 18,934 nonblank lines. The owner rebuilt all 144 source-reverse dependents and reused 68 source-transitively unchanged parent artifacts. The validation checks 13,667 original transitive compilation bindings. Twelve joint imports pass. The selected modules own 7,732 declarations with only the audited standard axioms. Diagnostic scripts, the comparison lemma and both new CLI probes are additional research code. The figures cover optional212, not the newer public-insertion proof closure or the production program. [Whole build and source costs](evidence/selected212.json) · [Transitive bindings](evidence/transitive-bindings.json.gz)

## Reproduce

Use the selected optional212 bundle and its immutable ordinary fixture. The assembler verifies the parent build script and the hashes of every source it uses. It creates a new bundle directory for each variant. The original bundle builder creates a fresh output directory for each build. Use its reported olean directories for the paired replay.

```sh
python3 prepare.py --parent "$PARENT_BUNDLE" --out "$NORMALIZED_BUNDLE" --variant normalized
python3 prepare.py --parent "$PARENT_BUNDLE" --out "$ABLATION_BUNDLE" --variant ablation
python3 "$NORMALIZED_BUNDLE/build.py" --lake "$LAKE" --mathlib "$MATHLIB" --jobs 3
python3 "$ABLATION_BUNDLE/build.py" --lake "$LAKE" --mathlib "$MATHLIB" --jobs 3 --root DirectOperation
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --original-bundle "$PARENT_BUNDLE" \
  --original-imports "$ORIGINAL_OLEAN" --normalized-imports "$NORMALIZED_OLEAN" \
  --ablation-imports "$ABLATION_OLEAN" --fixture "$ORDINARY" --output "$REPLAY_OUTPUT"
```

The replay regenerates each variant, records before and after source hashes, checks successful output bytes for both old controls, and checks exact refusal text and exit status for the negative case. It verifies all 29 invocations in a new output directory. [Replay](replay.py) · [Portable assembly](prepare.py)
