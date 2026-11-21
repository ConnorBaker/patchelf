# Deriving an actual name effect with stock WP

Accepted root checkpoint,2026-11-13 00:59 UTC. The complete27-module fresh
build, immutable runtime/matched controls and C emission checks pass. This is an actual comparison-removal experiment, not a concise
replacement, parser elimination or source-only constructor-totality result.

## What changed

The accepted redirection constructor still compared the fresh name vector with
the requested vector. The new isolated replacement removes that comparison and
its error branch, deriving the exact same namesEffect proof from the same actual
observer and emitted writes. It adds no runtime reader or geometry guard.
Every Result field and downstream theorem remains identical, and every other
runtime guard remains. The original constructor is replaced in this variant's
import graph; frozen originals and production code remain unchanged.
[Actual variant](denotation/name-only/redirect/derived-names/RedirectNameOnly.lean),
[exact source/check inventory](denotation/name-only/redirect/derived-names/contract-and-check-inventory.json),
[independent source review](denotation/name-only/redirect/derived-names/ADVERSARIAL-REVIEW.md).

## One executable observation, not a second semantics

[CaptureFacts](denotation/name-only/redirect/derived-names/CaptureFacts.lean)
uses whole-parser vcgen over the existing NameOnly.capture, two concrete Except/
attachment specs, and Except.of_eq_wp to derive its actual name-read equation.
It does not manually reproduce the capture pipeline. The exact RC concrete
Except WP has success and error postconditions; its soundness theorem applies
to the actual concrete result. Error post=True here expresses conditional
correctness, not availability. Source/target capture successes come from the
constructor's actual execution, not caller-supplied desired-name evidence.
[Pinned concrete Except WP](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Std/WP/Monad/Instances.lean#L208),
[concrete result soundness](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Std/WP/Monad/Sound.lean#L238).

Pool equality could not be assumed merely because source-pool bytes were framed.
[PoolFacts](denotation/name-only/redirect/derived-names/PoolFacts.lean) extracts
actual linked-STRtab facts from executed source checks. The
[geometry theorem](denotation/name-only/redirect/derived-names/Geometry.lean)
uses actual source GNU uniqueness and the checked GNU-size-only row update:
GNU kind/link stay fixed, selecting the same dynsym occurrence; that row's
STRtab link stays fixed, selecting an unchanged actual table row. Both actual
captures therefore use the same pool offset and size. This uses existing
cross-role coherence and introduces no new geometry test or header/PHT replay.
It depends on the declared coherent section-backed profile.

[NameTransport](denotation/name-only/redirect/derived-names/NameTransport.lean)
then transports the actual CString reader through the whole-pool byte frame.
The selected row uses the same scalar32 inverse as nameOffset; every other row
stays equal. Existing Batteries/Mathlib traversal laws lift those actual read
equations to the whole vector. The derived vector is equated with the actual
fresh capture's vector. No desired-target-names premise, alternate CString
grammar or hash-collision inference supplies the conclusion.
[Existing CString transport](denotation/GrowthCStringLaws.lean),
[pinned successful traversal law](https://github.com/leanprover-community/batteries/blob/4af7237d146261353907b06a01b6f3fc06cfa067/Batteries/Data/List/Lemmas.lean#L277),
[pinned indexed Forall2 law](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/List/Forall2.lean).

This is a concrete application of modern Lean WP to the existing executable
interpreter. WP handles provenance/monadic composition; ELF role semantics and
physical noninterference supply the essential premises. It does not synthesize
those premises or turn conditional correctness into totality.

## Independent acceptance

The [37 immutable actual-operation controls](design-audit/derived-name-only-root-replay.json)
and [eight matched-request commands](design-audit/derived-name-only-matched-root-replay.json)
pass. Actual outputs/rejected sentinels match the baseline for all37 identical
requests. Both actual native outputs return direct/pointer42 and old-name queries
exit3; source baselines also execute. A separate root reader checks all18accepted
outputs across the replays, including names/candidates, selected fields, whole
pool, SHT effects and physical writer frames.
[Actual-output observations](design-audit/derived-name-only-root-output-observations.json),
[contract/source and37-case comparison](design-audit/derived-name-only-contract-comparison.json).

Both frozen operation leaves generate C. The baseline name-mismatch error
literal is present; it is absent from the derived version. This is an emitted
branch control, not a claim that every comparison disappears or runtime improves.
[C evidence](design-audit/derived-names-codegen.json),
[integrated root acceptance](design-audit/derived-name-only-adversarial-review.json).

## Costs and remaining limits

The [independent fresh local graph](design-audit/derived-name-only-verification.json)
is3083physical/2694nonblank versus2698/2332: **+385/+362**. Four helper modules
add238/222; the constructor grows275/249→303/277; the newly imported existing
CString proof module adds119/112. The unchanged CLI is15/14. Standard Lean/
mathlib dependencies are prebuilt/pinned; every local project source is archived
before its independent compilation. All proof/spec/helper costs are included,
and zero production lines are retired. If the existing CString proof library
is already required elsewhere, the marginal local increase is still266physical/
250nonblank; the concision conclusion remains negative.

The actual target capture still reads names. Only their equality comparison is
removed. The proof uses the later checked section effect; later-rejected
multi-fault executions may report a different first error. There is no universal
old/new first-error equivalence theorem or source-only success theorem. Broader
ELF classes, sectionless objects, SysV/version/full resolution and auxiliary
symbol-index semantics remain outside this profile.

This establishes constructive derivation of a real public consequence. It
refutes a concision claim for this implementation: adding post hoc provenance
and geometry proofs is more source than retaining the checked predicate. The
proof isolates useful shared laws, but does not justify adopting a larger
adapter layer as the final port design. The next representation question is
whether local role coherence and name references can be carried intrinsically
instead of reconstructed from duplicated observations. That is a new measured
design question, not an established saving or a requirement to impose one global
ELF object, graph or section-table policy.
