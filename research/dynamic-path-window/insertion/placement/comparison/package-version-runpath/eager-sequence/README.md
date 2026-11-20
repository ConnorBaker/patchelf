# Eager VERSYM observations on rehome and standalone RUNPATH removal

A source qualification entails success of the same package-qualified insertion and fresh removal. Each of the three buffers independently selects its program headers, DYNAMIC table, eager main and PLT relocation phases, and their VERSYM halfwords. The ordered (symbol ordinal, masked 15-bit version index) values agree at source, emitted middle, and reopened output. GNU provider/requirement and definition meanings agree across both elected string views on the same execution. [Useful-source theorem](EagerRehomeUseful.lean), [actual source-to-output proof](EagerRehomeSequence.lean) and [ordinary pool companion](NormalPoolVersions.lean).

The source program computes the candidate LOAD mapping for each two-byte query at DT_VERSYM + 2 × symbol ordinal. A selected cell must remain at its file offset in the planned LOAD map, have byte permission through the actual insertion schedule, and lie outside the future removal writes. The sufficient resource keeps both bytes although the public observation masks the hidden bit. The same model admits absence of DT_VERSYM and skips the counted RELATIVE prefix. It preserves the existing eager profile’s limits, including its role selection and refusal of the IRELATIVE second pass. The observable values omit file offsets. [Source numerical permission](EagerPlacedBudget.lean), [actual halfword reads](EagerPlacedCell.lean) and [scheduler interpretation](EagerScheduleData.lean).

| Request for shared on pinned AArch64 input | Source qualifier | Actual observation |
|---|---|---|
| Original no-spare dynamically linked file | Accepts | Four main and three PLT reads survive. Ordinal 6 retains version 2. |
| Point ordinal 3 into the moved GOT word | Refuses | The GNU-only public caller changes 32224 to 31776. |
| Point ordinal 3 into the changed PT_DYNAMIC program header | Refuses | The GNU-only public caller changes 32224 to 31776. |
| Point the same query into the retained NOTE | Accepts | Seven values agree across independently reopened bytes. |
| Point outside all eligible LOADs | Refuses | The original halfword decoder already reports a mapping error. |
| Remove DT_VERSYM | Accepts | All three public reads return absence. |
| Set DT_RELACOUNT to zero | Accepts | Three additional main rows demand the index-zero halfword. |

The controls mutate one DYNAMIC tag or its value in the pinned original and compare the actual interpreters. They are file observations. Native loader execution of the modified GOT, PHT and NOTE examples was outside this run. The separately documented native GLIBC alias controls exercise a different question. [Exact source/output hashes and saved reads](results.json) and [portable generation and checks](controls.py).

The GNU-only source/useful sequence closure has 394 modules and 33,580 physical lines. The joined eager and GNU useful theorem has 400 modules and 33,854 physical lines, a cost of 274 added lines. The eager diagnostic CLI has 400 modules and 33,865 physical lines. The ordinary pool GNU source→middle→removal theorem is a distinct cone. This addition retains more observations and retires zero ordinary production code. [Computed costs and bounded-axiom audits](verified.json).

Build using the pinned Lean 4.36.0-rc2, matching mathlib checkout, and verified joined research parent. The parent must include the GNU rehome and normal frames modules identified by hash in the compressed catalogue. Run `python3 build.py --lake /path/to/lake --mathlib /path/to/mathlib --parent-imports /verified/imports --out /new/build`, then `python3 controls.py --lake /path/to/lake --mathlib /path/to/mathlib --imports /new/build/imports --original /fixtures/original-no-spare.elf --out /new/controls`. The original input SHA-256 is a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635. Each run uses physically distinct input and output paths. [Closure and per-file costs](sources.json.gz).
