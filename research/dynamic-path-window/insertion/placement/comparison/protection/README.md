# Computing the protection required by a DYNAMIC move

A file-backed address, pre-seal write permission and the pages later sealed are three observations. The DYNAMIC descriptor and its complete LOAD owner each supply a write bit. The owner also supplies a memory extent and a file origin. After sealing, the page observer reports the 4, 16 and 64 KiB intervals and separately checks the program header table mapping. The proof and experiments here use the current AArch64 research profile and its contiguous allocation family. [Actual observer](../../../InsertionContext.lean)

## Deriving the placement condition

Write s for the original common RW and RELRO start, h for the original RELRO end, w for the new DYNAMIC width, and e for its backward extension. The new DYNAMIC occupies [s−e, s−e+w). The new RELRO interval begins at s−e and ends at h. All arithmetic is on natural numbers and the admitted placement has e ≤ s and e ≤ w. Let H be h rounded down to 64 KiB.

* Nominal containment and all registered rounded containment tests reduce to s−e+w ≤ H.
* All three pairs of reported protection endpoints stay equal exactly when e ≤ s mod 4096. The upper endpoints stay equal because h stays fixed. The 4 KiB lower endpoint is the tightest constraint under backward extension.
* If the allocator can use at most *inside* bytes after s and *preceding* bytes before it, proof of existence and alignment reduces to the existing aligned-budget theorem applied to min(inside,H−s), with the separate test s ≤ H. This computes the feasibility of this particular layout family. [Budget and endpoint equivalences](ProtectedPlacement.lean) · [Previously verified alignment calculation](../../AlignedPageBudget.lean)

The arithmetic allows an apparent improvement. At s = 65520, h = 65584, w = 32 and inside = 32, extending by zero crosses H = 65536, while extending by 16 fits. We checked whether this distinction can occur with the real source's accepted observation. The old DYNAMIC has positive memory size, starts at or after s and ends before or at H. Its indexed program entry stops the zero-byte prefix scan no later than its first byte. Hence actual prefixSlack ≤ old DYNAMIC start − s ≤ H−s. Capping it again has no effect. This derives rounded containment for the existing chosen extension from the old file, without an additional writer guard. The lower endpoint retention condition remains necessary. [Actual source observation through vcgen](SourceProtection.lean) · [Actual prefix scan](PrefixProtected.lean) · [Combined theorem](PlacementProtection.lean)

## Emitted bytes and scope

The source-qualified construct_preseal_owner result uses the existing constructor, target header reader and actual target program-table reader. It identifies one complete LOAD for the calculated DYNAMIC interval, proves that it is writable, has sufficient memory, and maps the correct file origin. It requires the prior source byte compatibility for the selected LOAD geometry, plus a source condition on the RW flags column. That last condition preserves all flags, a sufficient restriction for a consumer of one bit. The DYNAMIC descriptor's own write bit requires its own column correspondence. The existing map reader alone does not read flags. [Constructor and flag proofs](PresealOwner.lean)

The integrated [construct_protection_readback theorem](ProtectionReadback.lean) reads the emitted ELF header and PHT, selects that file’s own DYNAMIC and RELRO rows, and proves the projected guards and retained protection endpoints together on that file. Its caller supplies the prior geometry conditions, independently checked old context, flag and RELRO column compatibility, and the 4 KiB residue bound. Global kind retention follows from the existing LOAD-column conditions. The single source WP proof also supplies DYNAMIC writability. This avoids independently generated overlapping vcgen declarations that the first joint import rejected.

The construction still needs target Boundary discovery, watch/code/GOT interpretation and PHT address/coherence to establish the full context. Effective permissions also depend on mappings and native relocation/sealing. [Actual program-table selection](RelroSelection.lean) · [Source conditions to emitted bounds](EmittedProtection.lean)

The eight new theorem modules contain 543 physical lines; including the benchmark and fixture drivers, all new Lean comparison files contain 709. The full readback imports 162 project and research modules with 17,883 physical source lines including erased proofs. Those are research costs outside the selected release. A typed row construction should be measured against this entire caller contract.

A one-byte control changes the source DYNAMIC flags from 6 to 4. The original and changed file both satisfy the source placement, header, LOAD geometry and both flag-column compatibility checks. The emitted LOAD is writable in both. Only the original’s source and target pass the context write check. Exact retention of a flag value proves useful only together with evidence that its source value satisfies the requested property.

### What shortened the implementation?

The existing PageEffect proof applies vcgen directly to the finite three-page traversal. Unfolding mapM and its loop eliminates manual list-index transport. This removes 11 physical lines from the selected sources. The CLI imports the same 13,260 lines as before. Trying induction on Forall₂ for a separate actual traversal saves one line in a 459-line module; we left that alternative outside the selected build.

The iterator comparison composes Std’s range iterator, takeWhile and length, then proves equality for arbitrary predicates using their toList laws. Lean’s compiler-side simplification attribute can substitute this implementation while logical callers still refer to prefixSlack. Direct C inspection showed the original list implementation materializes a range and the iterator uses a stepping loop. In three compiled-interpreter trials on the original fixture, 1,000 immediately rejected scans took median 3.994 ms with the list and 1.259 ms with the iterator. In the long-scan control, with real metadata and a zero buffer, the medians were 2.769 s and 2.772 s. These worker timings exclude parsing. The generic native microbenchmark with a cheap predicate overstates the improvement for this full predicate. [Actual compiler equality](PrefixSlackCsimp.lean) · [Worker and inputs](ActualBench.lean) · [Raw trial outputs and source costs](verification.json)

The shared-predicate variant puts the compiler equality on a generic prefix length and writes the ELF predicate once. The actual writer plus three unchanged proof clients compiled. The generated writer calls the iterator helper. The whole writer grows by 16 physical lines, including imports and proof, so this variant stays outside the selected release. A separate selector refactor lets DYNAMIC and RELRO call one tag-parameterized proof. The four affected modules grew by 67 physical lines with the extra RELRO contract. Neither experiment justifies selecting the scalar architecture on grounds of brevity. [Iterator change](iterator-allocation.patch) · [Shared selector change](shared-selector.patch)

## Source and replay

Use the pinned Lean and mathlib checkout and the extracted and built insertion archive. The script compiles the comparisons into a fresh directory, audits every owned declaration and imports them jointly with the release modules. It checks six source controls and the two actual output flag controls.

```bash
python3 verify.py /path/to/lake /path/to/mathlib4 /path/to/extracted-bundle /path/to/successful-build
```

The source controls use literal RUNPATH text xxxxxxxx. The write-bit comparison uses /example. The selected public checker is separately exercised in the release archive. [Hash-bound requests and results](controls.json) · [Independent verification and measured comparison costs](verification.json)
