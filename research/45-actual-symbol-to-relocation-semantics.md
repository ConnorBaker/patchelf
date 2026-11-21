# Actual symbol lookup computes relocation meaning

> Later boundary audit: sectionless runtime ordinary-symbol meaning does not
> require the accepted profile's section-count bound. The old capture also uses
> SHT-derived symbol bounds and restricted GNU, so deleting one guard would not
> generalize this pipeline. [Verified source/native audit](denotation/denotational-redesign/symbol-resolution-design/sectionless-review/README.md).


Accepted bounded checkpoint: 2026-11-13 05:12 UTC. Root independently rebuilt all56 frozen
implementation/public modules, the replay CLI and combined law client on exact
Lean4.36.0-rc2. All48 independently frozen ELF cases and the actual Lean output's
native load checks pass. This closes a bounded previously external environment
premise; it does not select a concise whole-port architecture.
[Root acceptance](design-audit/symbol-consumer-root-acceptance.json),
[Fresh build](design-audit/symbol-consumer-root-verification.json),
[actual replay](design-audit/symbol-consumer-root-replay.json),
[source map and full costs](denotation/denotational-redesign/symbol-resolution-design/implementation/source-map.json).

## What executes and what is proved

The computation follows actual reference declaration→actual name→actual GNU
query→selected actual symbol row→ordinary linked value plus provider bias→the
existing typed relocation interpreter. The source query and output query are
conclusions from source-only canonical-wire, ordinary-definition and collision
capabilities and the existing rename result. `select` computes those source
capabilities; `Reference.read` computes source DT_RELA/DT_RELASZ/DT_RELAENT,
mapping, bounded occurrence and actual row/type/symbol association. No supplied
final resolver equality discharges this chain.
[Query and checker](denotation/denotational-redesign/symbol-resolution-design/implementation/OrdinaryQuery.lean),
[actual reference and theorem](denotation/denotational-redesign/symbol-resolution-design/implementation/ActualSelfReference.lean).

`targetMapped` and `targetRead` derive actual output runtime discovery from the
existing structural and byte frames. `selfReference` derives actual source and
target evaluation as the same explicit modular64 `Store64`, using the unchanged
`TypedDenotation.denoteBytes`. The semantics is executable; the proof concerns
that computation. There is no second relocation backend. All audited new
declarations use only the recorded standard axioms, with no `sorryAx`.
[Combined axiom audit](design-audit/symbol-consumer-root-verification.json),
[original interpreter](denotation/typed-relocations/TypedDenotation.lean).

## Independent challenges and results

The oracle was frozen without candidate implementation input. Root reviewed
actual ELF words and output frames before candidate replay. This found an
oracle bug: zero DT_RELASZ had no bounded occurrence yet was labelled accepted.
The oracle was corrected and both-endian counterexamples retained before
candidate testing. A second correction distinguishes source capability success
from the self-object load-context requirement. Neither oracle correction was
inferred from candidate behavior.
[Corpus root review](design-audit/symbol-consumer-fixtures-root-review.json),
[retained histories and manifest](design-audit/symbol-consumer-fixtures/README.md).

The48 cases split into14 source successes and34 rejections, equally across
little/big endian. Ten successes meet the self-object context. Four deliberately
different provider/requester biases test the algebraic interpreter and are not
instances of the closed self-context theorem. The14 actual outputs match the
independent bytes, queries, selected values and both stores exactly. Rejections
leave an existing output sentinel untouched. Controls include corrupted source
GNU chains, named collisions even with unsupported weak candidates, wrong
symbol association, zero/partial tables, unsupported symbol attributes,
NoName versus named-empty, raw byte names and modular overflow.
[Exact requests, outcomes and hashes](design-audit/symbol-consumer-root-replay.json).

Separate native processes observe original OLD and actual Lean-produced NEW
return42; OLD lookup on the renamed output fails. `dladdr`, actual path and
file device/inode bind the observations to those files. Actual ASLR bias,
relocation site and stored address are checked. These are stock AArch64 loader
observations, not universal loader-adequacy proofs; BE fixtures are never
executed as host objects.
[Native records](design-audit/symbol-consumer-root-replay.json).

The first root CLI build also refuted an API guess in an earlier design sketch:
`Option.flatten` is unavailable in this exact RC. The final code and corrected
CLI use `.toOption.bind id`; the interrupted build record is retained. This was
a harness error, not an implementation failure or evidence against monadic
composition. Exact compiled applications remain the standard for Lean claims.
[Initial record](design-audit/symbol-consumer-root-verification.interrupted.json),
[corrected harness](design-audit/symbol-consumer-harness/SymbolConsumerMain.lean).

## Cost and remaining design obligation

The mandatory union is56 modules,7864 physical/6934 nonblank lines: unchanged
byte/public graph5742/5068, original typed dependency closure1683/1471, new
consumer439/395. The replay CLI adds47/47 separately. Added semantic coverage
therefore costs2122/1866, with zero production retirement. Whole-port concision
remains unresolved. Charging only the439-line consumer would hide its imports.
[Root cost calculation](design-audit/symbol-consumer-root-verification.json).

The declared interpretation covers one ordinary strong GLOBAL/default
OBJECT/FUNC self-reference, source canonical GNU bytes and no other named OLD
or NEW collision. It does not establish arbitrary GNU validity, versioned or
interposed resolution, dependency closure/scope, weak-zero/TLS/IFUNC/ABS,
writable memory, complete relocation-table execution or process equivalence.
The source capability checker consumes an already successful byte rename;
symbol-operation availability and eliminating its target validation are still
open. The same-object equality restricts the declared load context; the two-bias
algebra itself does not require it.
[API and explicit limits](denotation/denotational-redesign/symbol-resolution-design/implementation/API.md),
[reviewed design](44-actual-symbol-consumer-design.md).

The next design review must use this real consumer to test a concrete reduction
in semantic/proof duplication. More partial profiles alone would not answer the
user's architecture or concision request. Preserve actual input/output
interpretation and useful availability obligations, charge complete closures,
and reject reductions achieved by dropping guarantees. Independent reviews found no new blocker in the bounded theorem and identified
a concrete dependency issue: `TypedRows` imports the old coupled-symbol graph
for one unchanged `relocationParts` primitive. A separately frozen shared-leaf
extraction is now authorized, with both consumers checked and complete closure
costs measured. This is dependency hygiene before an architectural comparison,
not a denotational architecture win.
[Current plan](18-research-plan-and-decision-log.md),
[architecture](21-architecture-and-implementation-map.md).

## Subsequent independent boundary controls

Fourteen separately frozen controls also pass root replay (four successes, ten
rejections). Actual named physical row0 OLD/NEW collisions are rejected despite
lying before GNUfirst; this tests the declared sufficient admission, not a proof
that such a prefix exclusion is necessary for selected lookup. FUNC is accepted;
COMMON, actual section-count boundary and selected zero value are rejected by
this profile. An unmapped nonzero linked value is accepted and computes a store
intent. Root checked its absence from every PT_LOAD memory range: this is a
concrete counterexample to inferring memory validity from the theorem. FUNC in
a data section likewise supplies no call-safety theorem. These fixtures are
never native-executed. The original48-case archive is unchanged.
[Independent supplement](design-audit/symbol-consumer-fixtures/supplementary/README.md),
[root actual-word review](design-audit/symbol-consumer-supplement-root-review.json),
[root14 replay](design-audit/symbol-consumer-supplement-root-replay.json).
