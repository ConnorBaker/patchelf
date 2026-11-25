# What alignment can the enlarged finalization array promise?

One extra C callback in the upstream LLD version fixture lets the compiler and linker choose the original array alignment. We compiled the same source with an 8-, 16- and 32-byte alignment requirement. Every original and edited executable printed 42. Both writers returned the requested RUNPATH. Yet the first writer emitted two headers that violate the ELF requirement that a section's virtual address satisfy its declared alignment. The 47 passing ordinary scripts gave identical results on the two writers. [Source and complete file checks](check.py) · [Upstream suite](../suite/README.md) · [ELF gABI §3.2](https://gabi.xinuos.com/elf/03-sheader.html#section-header-table-entry)

| Linker alignment | Original array address | New array address | First writer's declaration | Corrected declaration |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 0x220930 | 0x220928 | 8 | 8 |
| 16 | 0x220930 | 0x220928 | 16 | 8 |
| 32 | 0x220940 | 0x220938 | 32 | 8 |

A callback cell with an original 32-byte requirement still occupies its original aligned virtual address. The enlarged array begins one word earlier. For a positive declared alignment, the strongest divisor of that declaration the enlarged array can advertise is the gcd of the declaration and the new address. On an originally aligned array, those divisors are exactly the common divisors of the declaration and the prepended width. Lean's core divisibility theorems prove this directly. ELF also permits a zero declaration, which the writer carries through separately. A program can read the new section alignment or the increased array count. [Checked arithmetic](Alignment.lean) · [Corrected section assignments](../FirstRunpath.lean) · [Independent callback observer](../callbacks/README.md)

Each run checks the alignment of every allocated section, the exact address and bytes of the original callback cells, the decoded prepended legacy address, the fresh path and native execution. I also reran the ordinary corrected editor on the two independent programs whose callbacks print BHML and BMHL. All recorded fields except the tool identity agreed with the first candidate, including the changed compiled-table reading. [Initial outputs](original.json) · [Corrected outputs](corrected.json) · [Callback replay](callbacks.json)

Run `python3 -B research/denotation/first-runpath/joint/alignment/check.py` from the research checkout. Add `--expect-invalid` to rebuild the rejected candidate from its original commit. An optional executable argument checks another build on the same inputs. The standalone proof compiles with Lean 4.36.0-rc2 under `-DwarningAsError=true` and passes `leanchecker --fresh Alignment`. [Pinned build](../package/check.py)
