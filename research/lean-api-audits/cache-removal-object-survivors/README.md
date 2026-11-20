# Cache removal and surviving object tables

The d08b074f checker takes a fast path when the two independently read object meanings are equal. When their table ordinals differ, the checker verifies a canonical cache deletion, including agreement of the entire emitted section-header table with that of the cache remover. A Linux object lookup reads symbol and object values. A raw section-header client may additionally observe table origins and alignment.

On the installed Nix libnixstore input the removed NOTE has section index 38. The linked DYNSYM moves from 39 to 38. Adjusting the old ordinal by the elected deletion is sound for every surviving occurrence under that specific deletion, including duplicates. SurvivorLaw proves this using Lean's existing indexed-erasure lemmas. Independent mapped runtime-only observations keep their original identifiers. Both the source object policy and the canonical-removal check continue to apply at their existing call sites.

| Emitted-file intervention | d08 cache/object check | Projected section-kind, object and NOTE check |
| --- | --- | --- |
| Actual ordinary path output | accepts | accepts |
| Change only nonallocated .comment alignment from 1 to 2 | refuses | accepts |
| Change one live declared object's first byte | refuses | refuses |
| Add second static symbol table to each side | accepts | accepts |
| Exchange its place with the large, different table | refuses | refuses |
| Add two equal, separately backed small tables to each side | accepts | accepts |
| Exchange those equal tables' physical origins | refuses | accepts |
| Add source GROUP member 39, emit corrected member 38 | refuses | accepts |
| Retain GROUP member 39, now a STRTAB | refuses | accepts |

The duplicate SYMTAB controls intentionally exceed the gABI limit of one SYMTAB per file. The GROUP controls are malformed for ET_DYN because GROUP is restricted to ET_REL. These interventions distinguish executable checker policies without establishing a valid package domain for those header arrangements. [ELF gABI §3.3](https://gabi.xinuos.com/elf/03-sheader.html#section-type)

These are direct checker comparisons on constructed postimages. Only the first row is a normal product output. The seven cases without GROUP also exercised the installed Nix dummy store with the intended libseccomp provider. All seven commands succeeded. A separate dlsym byte probe returned 78 on six and 79 on the damaged object. The GROUP cases independently exercise the original deletion refusal. The projected check admits both the corrected and stale group. Ignoring the canonical deletion would broaden the unscoped caller even if all elected object payloads agree.

Candidate 098dd891 supplies the previously acquired cacheOwner result to the same existing cache-removal implementation. Its subtype ties the supplied value to the actual computation on the original input and parsed ELF. The old two-argument removeWithProgramMap entry point stays in use. Legacy and Reuse compare actual frozen d08 implementations with the candidate and prove equality by definitional reduction, including arbitrary supplied object meanings, map results, and diagnostics. Generated C calls cacheOwner once and passes that result into removeWithOwner on the changed path. The 105 project sources reachable from Patchelf.Main increase from 29,410 to 29,415 physical lines and from 26,366 to 26,370 nonblank lines. Both changed modules and the comparisons were strictly compiled with Lean 4.29.1. This trial has no independent native build or performance measurement.

To reproduce, use a coherent d08 Lean library for Compare, Group and SurvivorLaw, and coherent candidate imports for Legacy and Reuse. Supply fixtures.py with the original cached library, its d08 fitting normal path output, the original one-byte object-damage control and a fresh directory. Verify the three input hashes in receipt.json first. From the generated directory run Compare with source followed by clean, metadata and damaged, then duplicate-source with duplicate-output and swapped-output, twins-source with twins-output and twins-swapped, and group-source with group-correct and group-stale. Group takes group-source alone. The generator depends on the exact installed input and verifies the selected static symbol record. The SHA-256 of every generated file was checked against the actual consumer inputs. All evidence is local to these original inputs and requested observations.

For the SHF_INFO_LINK pair, an original PROGBITS header at index 31 points at the DYNSYM at 39. The two target files differ by one sh_info byte. DYNSYM survives at 38. The stale index 39 now refers to the section-name string table. The presence of SHF_INFO_LINK elects this index explicitly, irrespective of the bytes loaded by the native guest. [ELF gABI §3.4](https://gabi.xinuos.com/elf/03-sheader.html#section-flags)

The actual d08 ordinary setter emits the stale file byte-for-byte. The d08 object checker accepts this file and refuses the corrected alternative. The projected checker accepts both. Correct SHF_INFO_LINK transport therefore needs its own source/effect equation. The strict sharing candidate preserves the observed d08 behavior for both targets.
