# Source and compiler binding costs for normal publication

| Actual caller on its own build | Modules | Physical | Nonblank |
|---|---:|---:|---:|
| OriginalNativeSet on final 979 | 115 | 29,706 | 26,629 |
| OriginalNativeSet on B | 115 | 29,704 | 26,627 |
| NativeBoth on B | 137 | 30,643 | 27,501 |
| PublicWitness on B | 138 | 30,707 | 27,561 |

The OriginalNativeSet source bytes agree between these builds. Its dependencies change from the former SonameRelocations qualifier to PathScalarRecords and the bounded reader. The line count for the public witness includes both external CLI modules (1,778 physical lines). Its source predicate selects a family, so identical theorem text with different imported readers does not establish equal source domains. NativeBoth additionally proves both independently declared STRTAB interpretations on all three files; PublicWitness computes the source evidence. [979 dependency inventory](979-native.json.gz) · [B dependency inventory](B-native.json.gz)

The 979 input is the final published-action proof with NativeSetFile source SHA-256 starting 4720ec26. A different earlier proof used a 35-line NativeSetFile and gave 29,655 physical lines. Matching every imported source and compiled artifact excluded that earlier inventory. Two research modules live under the Patchelf/Elf namespace. The owner classification was checked against actual production source files. [979 cost breakdown](979-cost.json) · [B cost breakdown](B-cost.json)

All 138 modules in B had 2,937 transitive project import pairs and 417 Lean artifact facets. Its 17 retained research modules matched the bounded-role verification on their entire source, dependency and artifact ancestry. Thirty research modules were compiled against the actual production build. The compiler-reported closure independently matches that build's source and object catalogue. The public witness uses a dependent proof of the publish action; filesystem success depends on that action's environmental IO. [Comparison with the core proof graph](../../VERIFY.md)

Recompute the census with check.py, selecting variant B or 979. Supply the source roots of the proof stage, production lean directory and Cli package with repeated --sources flags. Supply the actual compiler search path in order with repeated --lib flags. For B that order is the research stage's olean directory followed by the production and Cli build libraries. Source discovery verifies content digests. The dependency walk runs the pinned Lean compiler separately on each consumed file, verifies all available compiled facets, and compares the complete result with the committed ledger.
