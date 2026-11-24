# First resolution note and named DYNAMIC inputs

A GNU DSO can declare NEEDED libraries and a RUNPATH without any PT_NOTE. The previous cache constructor refused it before considering storage. The selected product at `18b26c364` builds the cache there. For an input already carrying a compatible NOTE it retains the previous placement. A program with a named DYNAMIC but no PT_DYNAMIC can also carry the information needed to build a cache. An AArch64 guest reads the resulting cache through the program directory elected by its kernel. [Final source patch](joined/refined/final.patch) · [DSO and named/runtime observations](joined/refined/cycles.log) · [Executing guest, warning and stale inputs](joined/refined/results.log)

## Package calls and stored descriptors

Two directories contain the same ELF dependency name and provide functions returning 17 and 29. The client has a genuine PLT dependency. After BUILD, its ordinary loader call returns 17 and the named section and live PT_NOTE both yield the exact descriptor for the first directory. Lean or C++ SET RPATH invalidates that cache, moves the provider call to 29, and another Lean BUILD records the new path. Going back to the first directory repeats the cycle. An unchanged BUILD produces identical bytes. Both SONAME writers can edit the Lean-cached DSO without invalidating this descriptor. The ordinary loader follows RUNPATH; the probe independently reads the mapped note with `dl_iterate_phdr`. [Source and full assertions](check.py) · [Native results](joined/refined/cycles.log) · [Runtime reader](../observe.c)

The newly allocated program row and the earlier writer's chosen row use the same cache payload, metadata writes and output checks. A PT_NOTE that is present but unavailable keeps the existing diagnostic. A present empty PT_NOTE remains eligible. A dedicated note removed by Lean becomes PT_NULL. The test observed one then two inactive rows after successive drops. C++ removed its row. Neither a null row nor an absent program note implies that other named sections are free storage. A separate input retains its original named GNU build-ID section at both its physical and virtual origins when the first cache NOTE is added. The old and new writers returned identical complete file actions, stdout and stderr on the exercised compatible, empty, unmapped, differently mapped and alignment-limited previously supported paths, including `--debug`. Stale named-only and runtime-only cache records still refused. [Standalone patch](command.patch) · [Controls](check.py) · [A failed universal replacement for the old writer](../README.md)

The reverse sequence exposed a limit. With C++ as the original producer, changing the path by either editor can leave the nonallocated .shstrtab with a nonzero virtual address. On that input Lean still refuses the subsequent BUILD at the existing directory requirement. Ordinary glibc successfully calls the new provider after the path edit. [Exact sequence](joined/refined/cycles.log)

## Which phase requires PT_DYNAMIC?

The first joined executable inherited an early `hasProgram` guard on reading the cache inputs. In upstream's section-only fixture, ordinary SET changed the named RUNPATH while SET plus BUILD failed and discarded the edit. Pinned C++ uses the named .dynamic and .dynstr here. When the resolver finds no NEEDED entries or search path, it reports a warning, skips cache publication and allows the preceding edit to publish. A real dependency with a total search miss exercises a second warning. An existing cache marker with an empty dependency set exercises the stale-cache error and preserves the output sentinel. The final editor reaches these cases by using the existing named, linked and mapped reads, resolver, stale-note check and publication path. [Rejected joined comparison](joined/results.log) · [Final result](joined/refined/results.log) · [Upstream resolver and stale handling](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2373-L2500)

A proposed move of that guard to every successful descriptor still refused a working program. Our executable has PT_PHDR and PT_LOAD, no PT_DYNAMIC, a named NEEDED for libstable.so, and no relocations. The program walks the initial Linux stack to get AT_PHDR and AT_PHNUM, finds the cached PT_NOTE and writes its descriptor to stdout. On the final Lean and upstream outputs the bytes match the fresh named descriptor exactly. Its successful execution establishes that the producer and this consumer can both work without PT_DYNAMIC. The linker script places its original LOAD at 0x20000 so the upstream and Lean outputs both run on this host. With the original starting address 0x10000, the C++ output placed a LOAD at zero and terminated with SIGSEGV here. [Guest](joined/refined/aux.S) · [Linker script](joined/refined/aux.ld) · [Byte and execution checks](joined/refined/check.py)

A separately linked DSO calls the same dependency through its PLT. After removing its PT_DYNAMIC declaration, Lean still refuses at the relocation inventory used to preserve original readers. C++ publishes a cache from the named tables. This distinction is observable in ordinary diagnostics. A subsequent comparison changed only the nonfatal warning sink. With stderr at /dev/full and debug disabled, `--set-os-abi FreeBSD --build-resolution-cache` on /usr/bin/true previously kept the destination sentinel. The final editor and C++ both publish exactly the source bytes with OSABI 9 and return success. The patch leaves error reporting and stdout at their original call sites. [Relocation and full-sink replay](joined/refined/check.py) · [Exact outcomes](joined/refined/results.log)

## Costs and reproducibility

| Candidate from 4af40f904 | Product Lean lines | Native SHA-256 prefix |
|---|---:|---|
| Previous command | 3,309 | 35c01572 |
| First-note addition alone | 3,317 | fa6a869d |
| Named-path change alone | 3,329 | 522cb973 |
| First joined command with early PT_DYNAMIC guard | 3,337 | ac17083f |
| Joined command with only the meaningful placement requirement | 3,336 | 54667737 |
| Selected command with best-effort warning | 3,336 | b75db648 |

The final source grows by 22 lines in Dynamic and five in ResolutionNote. ResolutionCache changes one existing line. The 66 C and 16 Lake adapter/configuration lines are shared. GNU physical line counts refer to the existing 17-module command import boundary. These changes extend behavior. They do not demonstrate whole-editor concision at matched behavior. The existing theorem for `publish` establishes agreement of the named and runtime cache read on success. The tests add independent original-file, process and downstream observations. They do not establish a general source-success or retention theorem for the new insertion case. [Previous whole-command boundary](../../../layout-options/debug/package-search/README.md) · [Existing publication theorem](../../../../../editor/Editor/ResolutionNote.lean) · [Standalone guarded patch](../../../named-dynamic/guarded.patch)

All patches here apply singly at the root of `git archive 4af40f904 editor`. Build in the extracted editor directory with Lean 4.36.0-rc2 and `lake build`. Each replay prints full native hashes. The C++ comparator is built from pinned `2b4b49d36`. The final unified patch SHA-256 is `64a2f5e6647c67c9b71811b791978e7a3c884e7f24b207ba1c5f2b208def0b5c`. Run these on GNU/Linux AArch64 with GNU cc and ld. [Comparison compiler helper](../../../../../editor/tests/comparison.py) · [Initial joined patch](joined/command.patch) · [Reader-only correction](joined/refined/command.patch) · [Final patch](joined/refined/final.patch)

```sh
python3 -B check.py BASE FIRST_NOTE UPSTREAM
python3 -B joined/check.py BASE FIRST_NOTE NAMED_ONLY FIRST_JOINED UPSTREAM
python3 -B joined/refined/check.py FIRST_JOINED READER_CORRECTION SELECTED UPSTREAM
python3 -B check.py BASE SELECTED UPSTREAM
```
