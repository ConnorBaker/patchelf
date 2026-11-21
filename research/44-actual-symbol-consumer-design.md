# Actual symbol consumer: reviewed design, implementation active

Historical design checkpoint:2026-11-13 04:53 UTC; implementation accepted as a
bounded result at05:12 UTC. The actual symbol→address→relocation consumer now
passes the independent full56-module build,48-case actual ELF replay and native
actual-output checks. Its added dependency cost is2122/1866; this is semantic
coverage, with no whole-port architecture/concision result.
[Implementation and adversarial findings](45-actual-symbol-to-relocation-semantics.md),
[root acceptance](design-audit/symbol-consumer-root-acceptance.json),
[frozen design](denotation/denotational-redesign/symbol-resolution-design/DESIGN.md),
[previous byte result](43-actual-needed-rebinding-and-shared-realization.md).

## The missing composition

The current symbol theorem interprets actual rebuilt GNU bytes as an ordered
list of candidate row indices. The typed relocation interpreter consumes a
symbol-value function supplied by its caller. Preserving candidates or raw
symbol payload alone does not derive that function. The proposed computation
follows actual reference index→request name→actual GNU query→selected actual
row→decoded linked value and provider context→relocation expression.
[Actual current lookup](denotation/denotational-redesign/finite-equality/candidate/ValidatedSymbolLaws.lean),
[same typed interpreter](denotation/typed-relocations/TypedDenotation.lean).

The first example is one AArch64 ABS64 self-reference in a closed single-object
scope. The selected definition is named, strong GLOBAL/default OBJECT or FUNC,
with an ordinary section index bounded by actual section metadata. Source OLD
and target NEW singleton queries must be derived from source uniqueness and
no other named OLD/NEW candidate of **any** attribute class, including physical
row0. The existing successful rename result supplies the actual output and
row/frame laws; no byte writer or stored decoded record is added.
[Exact contract and proof chain](denotation/denotational-redesign/symbol-resolution-design/DESIGN.md).

The original source's canonical GNU wire equation is an explicit source-only
capability: actual reader output equals the desired one-bucket/one-bloom form
computed from actual source names/count/first/shift. Successful source capture
does not already prove this. A source canonical check is a sufficient narrow
profile, not general GNU validity; comparing only two rebuilt outputs would
leave original-input meaning open. Target query success must be a conclusion.
[Actual wire reader and lookup law](denotation/name-only/finite-gnu/FiniteGNUWire.lean).

The actual RELA occurrence must come from DT_RELA7/DT_RELASZ8/DT_RELAENT9=24,
with a uniquely mapped extent, divisible size, bounded physical occurrence,
actual type257 and raw symbol association to the selected declaration. Its
unchanged actual bytes must follow from the existing retained frame. A detached
row, conveniently selected callback or assumed final address equality cannot
discharge this obligation. The result is equality of modular64 `Store64`
descriptions under an explicit load context; mapped writable memory and complete
process equivalence remain separate questions.
[Actual runtime ranges](denotation/denotational-redesign/finite-equality/candidate/RoleCore.lean),
[typed row interpretation](denotation/typed-relocations/TypedRows.lean).

## What the adversarial pass changed

The older predicate named `definedDefaultExport` is an object-local eligibility
observation, not an ordinary-address certificate. Actual source controls prove
that it admits TLS, IFUNC, COMMON, XINDEX, protected visibility, WEAK and version
index zero; its inputs do not include a symbol-table index. It rejects hidden
version, UNDEF, ordinary zero value, LOCAL and hidden visibility in the tested
fixtures. Fifteen kernel proofs,14 executable controls and an intentionally
false TLS-rejection theorem separate these findings from guessed feature
limitations. The older predicate is a different graph from the current arbitrary
eligibility parameter. [Exact predicate](denotation/symbols/Query.lean),
[controls and qualified provenance](denotation/denotational-redesign/symbol-resolution-design/controls/README.md).

Filtering unsupported same-name candidates out of the new ordinary decoder
could conceal relevant lookup behavior. The reviewed capability therefore
excludes all other named OLD/NEW rows regardless of attributes. The result is
still a declared partial ordinary consumer; no glibc selection adequacy is
claimed. Likewise a nonzero table slot is not enough to establish a semantic
name: actual `st_name=0` denotes NoName, while a nonzero offset can denote a
named empty string. [Independent remand and response](denotation/denotational-redesign/symbol-resolution-design/REVIEW.md),
[ELF symbol names/types](https://gabi.xinuos.com/v42/elf/05-symtab.html).

An ordinary provider value uses provider bias; the relocation destination uses
requester bias. Absolute symbols require no provider bias. TLS gives an offset
requiring additional context, and IFUNC invokes a resolver. A missing weak
reference can resolve to zero while missing strong references follow an error
path; the first consumer explicitly restricts reference binding rather than
silently mapping every failure to zero. UInt64 modular equality establishes no
memory safety. [Pinned address formula](https://github.com/bminor/glibc/blob/04e750e75b73957cf1c791535a3f4319534a52fc/sysdeps/generic/ldsodefs.h#L94),
[pinned weak-reference handling](https://github.com/bminor/glibc/blob/04e750e75b73957cf1c791535a3f4319534a52fc/elf/dl-lookup.c#L797),
[pinned IFUNC handling](denotation/typed-relocations/references/glibc-2.40-aarch64-dl-machine.h:188).

The ABI revision is part of the profile. The4.2 page and project Linux header
use two visibility bits; the live4.3 DRAFT page uses three. This audit verified
both instead of mixing their conventions. [gABI4.2](https://gabi.xinuos.com/v42/elf/05-symtab.html),
[gABI4.3 DRAFT](https://gabi.xinuos.com/elf/05-symtab.html).

## Concrete work and acceptance

Root independently compiled an actual selected-payload/address-expression
transport probe using existing `selectedRest` and byte-order equality. It adds
no stored payload. This verifies the proposed narrow API application, not
classification, query/provider or actual RELA adequacy.
[Probe source](design-audit/symbol-query-controls/SymbolPayloadTransportProbe.lean),
[qualified build](design-audit/symbol-payload-transport-probe.json).

The authorized implementation adds OrdinaryQuery and ActualSelfReference over
the frozen graph. An independent fixture owner is preparing actual ELF and
source-side/query/store oracles without candidate implementation input. Count
the complete added closure, including actual row extraction and existing typed
interpreter dependencies. Reuse unaffected prior behavior evidence; rerun it
if a changed dependency justifies that. A stored decoded-payload alternative
remains a design rival; a second full byte migration is not required to add
this missing interpretation. No line-saving estimate or whole-port architecture
selection is claimed.
[Current assignments and gate](design-audit/research-plan.json),
[root source/falsifier review](design-audit/symbol-consumer-design-root-review.json).

The design/API proposals below preserve the earlier research checkpoint.
Current accepted implementation and remaining limits are in [Report45](45-actual-symbol-to-relocation-semantics.md).
