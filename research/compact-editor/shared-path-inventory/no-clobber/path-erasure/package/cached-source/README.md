# Which cache BUILD prerequisite rejected Nix libpng?

The failing predicate on the 78a620b1 file is **`names.va == 0`**, where `names` is the section selected by ELF `e_shstrndx`. In this file .shstrtab has flags 0 and virtual address 0x710b0. The other three conjuncts of the directory check held. SHF_ALLOC was clear, 31 sections after insertion would fit below 0xff00, and the requested descriptor occupied 274 bytes. The selected command reported `unsupported cache section directory` and left the destination intact. [Flagged and bare package paths producing these bytes](../README.md)

The pristine Nix libpng-apng 1.6.59 had .shstrtab at section index 28 with address zero. Upstream first BUILD moved it to index 29, file 0x610b0, address 0x710b0 and length 273. A writable LOAD starting at file 0x60000 and VA 0x70000 covers those 273 bytes exactly at the declared file coordinate. The section text already included the NUL-terminated spelling .note.nixos.ldcache at index 253. When Lean cleared the cache during restricted SHRINK it cleared the cache section at index 27 and kept every later section index. Upstream's SHRINK removed that row and moved .shstrtab to index 28, retaining its address. Both outputs still decoded pixel 112233ff through Ubuntu zlib 1.3.

## Three rebuilds of the same file

| Rebuild | Active .shstrtab index | Active file offset / VA / length | New note index / name offset | Old section rows still identical |
| --- | ---: | --- | --- | ---: |
| Upstream | 30 | 0x807c0 / 0x907c0 / 293 | 29 / 273 | 1 of 30 |
| Lean with only the VA predicate removed | 29 | 0x80390 / 0x710b0 / 293 | 30 / 273 | 29 of 30 |
| Lean reusing the stored spelling | 29 | 0x610b0 / 0x710b0 / 273 | 30 / 253 | 30 of 30 |

All three rebuilt files supplied the same three-entry descriptor through the named section and live PT_NOTE. Each decoded the same PNG using the system inflate binding. A separate C client read the old section-name bytes at the original VA through dl_iterate_phdr. Removing only the VA check kept the original 273 bytes, but no readable file-backed LOAD covered the full 293 bytes advertised at the active section's VA. Upstream supplied a mapping for its new table, changed the bytes at the old physical and runtime coordinates, and reassigned index 29 to the cache. The reuse prototype preserved all 273 bytes at the original file offset and through that runtime mapping. The section has SHF_ALLOC clear. These fixed-coordinate observations apply to a client that explicitly reads them. [ELF and process observations](receipt.json.gz) · [Fixed-address client](live.c)

## Source change and limits

The prototype calls the existing StringPool.stored reader when the original section-name table has a nonzero address. The reader returns an index and its lookup equation. When it succeeds, the builder retains every original section row and appends the note's row using that index. Unallocated tables with address zero follow the existing construction. A nonzero address without a stored spelling still fails the directory check.

On the upstream-erased package, the prototype retained all 29 original rows with .shstrtab at index 28. A second ordinary upstream BUILD followed by SET left .shstrtab at index 30 with two occurrences at offsets 253 and 273. The prototype chose offset 253 and retained all 31 original rows and the entire live table. On pristine libpng, first BUILD produced byte-identical output to the baseline.

The nine dormant-name controls started with the same working second-cycle libpng. Each kept every live section name and the same pixel. The duplicate case had two terminated copies. The suffix case joined those two dormant strings with a plus sign, leaving the second copy as a proper suffix of a longer name. The absent case changed the first character of both dormant copies. For each spelling, the test left the mapped address in place, assigned a nonzero address outside every declared LOAD, and set the non-allocated section's address to zero.

| Original name representation | Mapped nonzero address | Unbacked nonzero address | Address zero |
| --- | --- | --- | --- |
| Duplicate | reuse 253 | reuse 253 | existing append |
| Proper suffix | reuse 273 | reuse 273 | existing append |
| Absent | refuse | refuse | existing append |

In the two unbacked success cases the program had no readable file-backed LOAD at the declared address before or after. The active file table and original section index still resolved and the public cache note was mapped elsewhere. On both absence controls the guard-only editor successfully rebuilt the package and decoded the pixel. Thus the prototype's absence refusal comes from its chosen placement strategy. The nonzero address alone says nothing about whether a runtime mapping exists. The original section has SHF_ALLOC clear.

The standalone Lean check covers an unterminated string directly on the original byte-array reader. It confirms the lookup error and an absent stored index, alongside a proper suffix, duplicate and absent spelling. It checks an arbitrary returned index's original-pool equation and the original lookup of any NUL-free name after a supplied prefix. Those equations cover string acquisition. BUILD still requires its existing note, storage, placement and publication conditions. [Kernel check](Lookup.lean)

The research patch applies to 1621f48b80cfb7032170476f48c108aba22ed255. It adds three net ordinary lines across ResolutionNote and StringPool. Qualifying the now-public reader in Resident changes three proof lines at zero net cost. The native grew from 8,897,424 to 8,897,880 bytes. It retains the existing name-copy/append path and removes no constructor. Rebuilding the registered proof graph first exposed Resident's private import. The adapter qualifies StringPool.stored at its two uses and the complete Audit target then passed. The measured scope is the registered proof roots and these package observations. [Build record](build.json) [Patch](reuse.patch)

To reproduce, build baseline 1621f48b, the same tree with only `&& names.va == 0` removed from the directory check, and a separate tree with reuse.patch applied. Use Lean 4.36.0-rc2 and `lake build patchelf` from editor, then `lake build Audit` from editor/proofs on the prototype. Build upstream 2b4b49d36b62690860414dd127f567be4f1f3208 as in the parent packet. Run `python3 replay.py REPO_ROOT BASELINE UPSTREAM GUARD_REMOVED REUSE receipt.json.gz`. [Replay](replay.py)

The gABI defines sh_name as an index of a terminated section name and sh_addr as the first address in the process image, or zero for a section outside that image. Its special-section table lists .shstrtab with no attributes. On the deliberately unbacked, nonzero-address variant the measurements establish on-disk name resolution, retained bytes and the running cache and PNG consumers. The address declaration on that variant does not satisfy the gABI rule for a section outside the process image. [ELF gABI §§3.2, 3.4 and 3.6](https://gabi.xinuos.com/elf/03-sheader.html)

The selected middle-section eraser now has an original-source construction for this four-dependency package, including retained directories, roles and original byte readers. [Typed source condition, controlled refusals and real SHRINK outputs](drop-original.md)

## Reused spelling and the first elected section

On the restricted SHRINK result `78a620b1`, every one of the 29 original section names after section zero resolves in the first 253 bytes of the 273-byte name table. The remaining 20 bytes are the cache name and its NUL. The public BUILD result `84cad16e` retains that pool and those 29 indices, then adds row 30 with index 253. The historical name-extension proof’s ordering and spelling conditions hold for this pair when its `base` is the 253-byte prefix. Its older reader API uses `Section.findNamed?`. The current executable uses `Section.Scope.lookup?`; the private RUNPATH projector selects different sections. The historical caller additionally requires an original zero-address name table and a fixed program directory. [Historical proof](../../../../../resolution-note/first-build/affine-resource/ReadNote.lean) · [Historical caller](../../../../../resolution-note/first-build/affine-resource/PackageFirst.lean) · [Current reader probe](NameReuseCases.lean)

Changing only the original `.comment` row’s name index to 254 gives it the valid suffix `note.nixos.ldcache`. The prefix-only test now refuses, while the ordinary publisher still produces agreeing named and runtime descriptors. Changing that index to 253 makes the earlier row the named cache section and the publisher reports a stale cache. The controls supply the descriptor read from the baseline published file. They exercise section election and publication for that descriptor. A general success theorem still needs the connection from the original placement and metadata permissions to the selected insertion, the emitted readers and the public command. Run the probe with `SHRUNK` and `REBUILT` pointing to the two files and `lake env lean /absolute/path/to/NameReuseCases.lean` from the selected editor. [Ordinary package construction](../late/publication.py) · [Selector and suffix cases](NameReuseCases.lean)

The [complete quiet in-place file law](compound-original.md) composes that source construction with actual provider probes, flagged path retention, cache publication and the ordinary writer. Two prefixes select different live zlib bindings and different final descriptors.
