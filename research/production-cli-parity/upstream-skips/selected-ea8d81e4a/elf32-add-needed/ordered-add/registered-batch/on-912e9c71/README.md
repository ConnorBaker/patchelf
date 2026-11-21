# Existing ADD source success on the integrated dependency command

Product: `912e9c71f720acba80fd6ded84fa51b76ca7d18b`, Lean 4.29.1.
The prior [cee source certificates](../on-ceeccc32/README.md) survive with **all
25 research sources unchanged**. Both the ordinary publication and separate
`FixedChain` external-span variant were re-elaborated and kernel checked.
No product source or executable was built here.

`AcceptedAdd.fromOriginal`, `fromPair`, and `Reissue.publish` still derive the
actual `flagFile` write/chmod action from original-source resources. The fixed
variant retains `Reissue.fromOriginal`/`fromSpan`; supplied original spans are
not replaced by future target success premises. All prior source restrictions,
registered readers, cache absence, allocation policy, permission/IO conditions
and supplied-span interpretation remain unchanged. This is ADD-only coverage;
it does not certify grouped requests or arbitrary loader/application semantics.

The changed common command constructs one `DependencyEdit.request`, but pure
ADD has empty removal/replacement operands. Its cursor is `none`; the existing
`addForeign` action is reached and published by `publishPathOrNeeded`. The old
`PublicAdd.reached_add` proof compiles unchanged, including ordinary/debug
options and one/two raw-byte operands. This retains the exact preexisting
`args`/`options` domain; an arbitrary collection of raw CLI flags is not
quantified by that theorem. No separate CLI was introduced.

## Verification and cost

`bindings.json.gz` records the complete ordinary graph and `chain.gz` the fixed
variant union. Every lower source and facet was checked against its donor,
every project import binding checked, and all project sources matched this
product. The single 146-module coherent lower prefix was copied by value and
its loan released. There were no product recompilations. The four changed
product sources induce a 16-research-module source reverse; all 25 research
leaves were rebuilt because prior research facets were retired, plus the three
fixed variant modules. Only `PublicAdd.olean` differs from the old ordinary
research artifacts; equality of downstream artifact bytes was not used to
skip their necessary rebuild.

| Complete cone | Modules | Physical lines | Nonblank | Project import edges |
| --- | ---: | ---: | ---: | ---: |
| Main | 146 | 34,177 | 30,622 | 343 |
| Ordinary public union | 171 | 35,740 | 32,080 | 381 |
| Fixed external-span union | 172 | 35,816 | 32,151 | 382 |

Both public unions grow 69 product lines over cee, zero research lines.
The two alternative BaseRead/ReissuePublic sources retain their existing names
and use separate import prefixes. Counting both variants together as stored
source identities gives 174 / 35,886 physical lines; that is not one jointly
importable graph. `cost.json` also counts verification adapters.
`audit.json` records exact SDK and source hashes. Kernel roots are OrderedAdd,
Registration, UsefulAdd, ordinary ReissuePublic and FixedChain (standard three
axioms only). The original 25 single-call, 24 restarted and non-UTF8 byte
expectations, original-source/refusal controls, and external-span bounds are
replayed unchanged; see `controls.json`. The independent [combined native receipt](../native-298e41ad/README.md)
(`925cd97d5e0362de1a9201ccf620cebde81f457e`) reruns all 25 ordinary + 24
restarted + 3 raw-byte publications with identical bytes. Its product
`298e41ad` differs from 912 only by the four case72 test files; native SHA is
`31a06eaba9c809edcdd3d1b6ccae825c9aaf3f2d1a565a1944451e56535dbcf1`.
This independent native evidence is separate from the kernel/VM proof graph;
no native build or loan was made in this lane.

## Upstream comparison

`cpp-replay.py RESEARCH_REPO PINNED_CPP` runs four genuine packaging commands
from the checked-in compiled/stripped originals, using the repository's finite
initial-byte reader, distinct outputs and input hash checks. `cpp.json` records
the result. Pinned upstream returns success and the requested ordered names
through PT_DYNAMIC, while all four original compiled-address enumerations lack
STRTAB. This stronger retained-reader observation is intentionally distinguished
from ordinary loader dependency semantics. No guest execution is claimed here;
the earlier stock guest controls remain separately scoped historical evidence.

Replay with the authenticated matching lower prefix:

```
python3 replay.py LOWER_PREFIX SDK_BIN --research RESEARCH_REPO
```

`--proof PREFIX` may reuse only exact source/artifact-matched research facets;
`--bindings-only` checks the full source/import graph and kernels. The replay
obtains unchanged historical sources and expected observations from their
tracked packets and rejects hash disagreement.
