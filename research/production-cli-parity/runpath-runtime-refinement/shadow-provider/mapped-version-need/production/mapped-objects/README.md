# Declared object contents during i386 dependency replacement

The two sides of a declared object are its bytes in the section's file extent, when it has one, and the initial readable memory at its link-time symbol value. They can differ even when ELF section and symbol fields remain identical. In the shadowed requester the section file points to 0x15a4 and an actual guest instruction reads from 0x55a4. Directly changing the mapped VERNEED filename word changed the guest's object from 8 to 42. In a separate instruction sequence the very same process prints the four object bytes and exits with the selected provider's return value. The edit must preserve 8 and change 35 to 88. [Same-process lazy and eager outputs](../../object-provider-4c55.json) · [Prior result](../../object-provider-eed.json)

The source planner in 136f2c8e elects each positive-size, defined STT_OBJECT in the supported ordinary allocated sections of SHT_SYMTAB and SHT_DYNSYM. It records its occurrence identity, optional section bytes and loaded bytes independently. A NOBITS section has no file payload; the page image can still contain file-origin bytes at that address. File-backed, zero-filled and inaccessible page reads use the existing ordered page interpretation. A final readable zero-fill covering the whole interval represents a large BSS by length. Runtime-only exports selected through DT_SYMTAB have a separate role observer. The result describes initial file and mapping contents; relocations and the selected provider can change later memory.

For indexed and spelling choices, the shared source reader finds each physical candidate byte that can reach an enrolled object. It checks the reverse file-page offset against the effective ordered page origin before adding the byte to the source licence. Equal-value overlaps can succeed. The general postcondition re-elects the meaning on the output, including after earlier provider-word or stored-index choices. When the provider word itself aliases the object, all four ordinary cases retain its old index 8. The normal command uses the previously implemented spelling placement. It creates no new mapping and consumes no anonymous zero window. The source and target retain the same program table, LOAD layout, lowest address and RELRO in these cases. [Nine byte and native comparisons](joined.json) · [Before the correction](predecessor.json) · [Matched inputs](../../occurrences.py)

| Registered observation | Source guest | Joined guest | GNU provider word in the output |
| --- | ---: | ---: | ---: |
| Same-origin or shadowed object | 8 | 8 | 8 |
| Same-origin or shadowed provider consumer | 35 | 88 | 8 |
| NOBITS object with a file-backed mapped word | 8 | 8 | 8 |
| Zero-filled BSS, four bytes or 64 KiB | 0 | 0 | 42 |
| Unchanged high byte in the provider word | 0 | 0 | 42 |
| Byte immediately beyond the provider word | 16 | 16 | 42 |

A second object on the original dependency spelling creates a genuine two-object conflict. Updating the filename index would change one object, and spelling the new name over the old bytes would change the other. The public command refuses and leaves the destination untouched. A hand-constructed layout putting the corrected 32-byte group at the explicitly chosen VA 0x8600 preserves both observations on these fixtures. The ability to do this in the finite example supplies no general ownership of that memory. [Exact sources, outcomes and donor](alternative-136.json)

A rejected executable at 72d90a4b searched an old read-only LOAD for zeros outside the registered section, object, phase and header intervals. It found VA 0x85c0. One displacement in an otherwise unchanged instruction now reads that previously zero byte directly, with no matching symbol or relocation. The original exits 0 and the published trial exits 1. All registered object and version checks on that edit still pass. The joined editor preserves the zero there and the original result 0. A second rejected prototype appended fresh storage and relocated the program-header table itself. In the tested QEMU environment the new PT_PHDR specifies relative VA 0xc000; at load bias 0x400000 the observed AT_PHDR is 0x408000 and glibc fails during bootstrap. Keeping old LOAD and RELRO rows does not preserve the loader's effective PHT in this trial. [Refuted normal executable](alternative-72d.json) · [Joined ordinary executable and PHT ablation](alternative-136.json) · [Independent reproduction](alternative.py)

The source licence proves the simultaneous fixed writes and protected first-NUL reads for the spelling constructor, and the occurrence resources imply success of the occurrence planner. The general implication from independent source conditions to success of the *complete* command on this newly enrolled object profile remains open. Normal CLI executions, including all nine successful byte/native cases, are finite evidence. [Related source and first-NUL laws](../README.md)

| Exact source | Main physical lines | All production Lean physical lines |
| --- | ---: | ---: |
| eed16cfa | 25,044 | 30,655 |
| 72d90a4b with the refuted allocator | 25,136 | 30,747 |
| 4c55badc using existing placements | 25,087 | 30,698 |
| 245578b1 after the role-reader work | 25,073 | 30,684 |
| 136f2c8e with shared object election and frame | 25,132 | 30,743 |

The 136f2c8e public Main cone grows by 59 physical lines against its own parent. The source spans and checked meanings are shared with existing writers. Ten paired ordinary cold-process runs per binary after three warmup pairs on the same-origin provider input produced identical bytes, with median wall time 117.4 ms at eed and 118.0 ms at 136f2c8e. The shadowed input changed output bytes as required; medians were 98.5 and 109.4 ms. These include process startup and do not isolate proof or algorithm costs. [Git source inventory](costs.json) · [Samples and peak RSS](timing.json) · [Measurement script](timing.py)

To reproduce the nine controls, generate the sibling occurrence fixtures, then run `python3 initial-objects.py OCCURRENCES EDITOR QEMU SYSROOT REPORT.json`. For the donor and PHT probes use the same first four inputs with `alternative.py`. Each runner uses fresh output files. [Native control script](initial-objects.py)

### Source proof on joined production 136f2c8e

The new wrapper preserves every successful output of the actual joined
`foreignReplace`. Its fallback callback runs only after the original choices
fail. The proof follows the shared `foreignWith` control flow, including
source role election, instead of running the constructors a second time.
The same build checked the existing first-NUL lookup, requested spelling and
fixed-read laws. Which original files admit a public replacement preserving
both object views remains a separate applicability question.
[Wrapper and lookup theorems](SpellingNames.lean) · [Six compiled sources and artifacts](proof-rebind.json).

[Source-qualified object projection and public swap proof](qualified/README.md).
