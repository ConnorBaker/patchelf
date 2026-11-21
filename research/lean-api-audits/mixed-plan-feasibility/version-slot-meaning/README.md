# What the mixed public checker retains from VERSYM

The selected public contract uses `MappedRequirements.rolesMeaning`. Its symbol projection retains export lookup, symbol bytes, names and objects. Separately it computes `VersionReference.bindings` for the original and freshly elected version tables. In the supported i386 import profile, an undefined default-visible GLOBAL/WEAK with a resolved nonzero-hash version request can preserve its binding even when its raw VERSYM halfword changes. The request carries the provider, names, hash and hidden flag from the version **auxiliary**. The lookup masks the VERSYM high bit, and equal requests can occur at distinct masked slot numbers. Outside the imported case `.exact raw selected` preserves the full raw value and selection. The version-need requirements and definitions are also retained separately. Role reading, source ownership, and applicability guards still apply.

The seven controls use the actual 87a mixed planner, actual before/after role readers, and the archived native normal CLI. Starting at `both-b`, assign mapped DT_VERSYM VA 0x801c, with four selected bytes at file offset 0x501c. Set mapped DT_RUNPATH's index to 31; the request's first counted byte then lands at 0x501f, the high byte of imported ordinal 1. Both actual mapped roles reacquire the changed halfword. The full native command uses a raw @file path and a simultaneous `libchoice.so → VER_2` request.

| Original modification | Imported ordinal 1 in first plan | rolesMeaning and native publication |
|---|---|---|
| Ordinary import, path starts 0x80 | 2 → 0x8002 | Agree, writes output |
| Set that high bit beforehand | 0x8002 → 0x8002 | Agree, writes the identical complete output |
| Set original symbol visibility to hidden | 2 → 0x8002 | Differ, destination sentinel survives |
| Original special slot 1 | 1 → 0x8001 | Differ, sentinel survives |
| Change operand's first byte to 0x81 | 2 → 0x8102, no matching slot | Differ, sentinel survives |
| Second actual auxiliary slot 258 has the same request as slot 2 | 2 → 258 | Agree, writes output |
| Second actual auxiliary slot 258 keeps its distinct version name/hash | 2 → 258 | Differ, sentinel survives |

All seven plans write the path starts at 4117 and 20511. The lower refusal says `mixed edit changes mapped version, object or symbol`; the normal command's eventual diagnostic is `distinct runtime DYNAMIC rows require another placement`. These are modified package fixtures with real input, output and reader evidence. Guest execution and general loader safety were outside this comparison.

`BindingLaw.lean` specializes the existing `binding_imported` theorem across original and fresh requests, and recovers exact raw retention when `ordinary` is false. It introduces no lookup implementation. A license on the original complete VERSYM bytes suffices for the table portion with preserved election; it is stronger than actual binding retention. A license based on a single physical range additionally requires a contiguous original origin, which the actual runtime byte reader need not require. No split-backing fixture was exercised in this packet. The equal-value overlap control matters for spelling placements that assign original protected bytes unchanged.

Replay with `python3 replay.py REPO SDK_BIN VERIFIED_87A_LOWER`. The lower is the unchanged 62-module closure recorded in the sibling mixed-plan-feasibility packet. The script uses the existing SHA-verified native via an in-memory descriptor, regenerates the originals, validates all full native digests/exit statuses, runs the role projections and kernel-checks the binding lemmas. No native build or production edit.
