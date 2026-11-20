# A typed DYNAMIC owner precedes the debug-only name convention

Product `6ee92e906d5523d6184b52046441e2ffe1c1f9fb` retains the ordinary runtime path projection and source-qualified publication theorem. It fixes two cases where the previous printer could return a different result while the requested observation stayed fixed.

* With no file-backed PT_DYNAMIC, one SHT_DYNAMIC elects the section and its numeric sh_link selects the pool. Adding an unrelated NOBITS section named `.dynamic` to the source now preserves the printed path B. Adding a second SHT_DYNAMIC produces the ambiguity diagnostic. In the preceding product the NOBITS name suppressed both outputs. Pinned C++ also stops at the NOBITS name. A genuine separate debug file, with neither a file-backed runtime table nor a typed section, still writes zero stdout bytes.
* Print-only requests with inert placement options now select the same query. In particular, `--force-rpath --print-rpath` prints the full requested string on the first 1,541-byte publication. With an empty RUNPATH and a nonempty RPATH, both option orders still print a blank line.

The print-only projection deliberately observes the mapped runtime pool on conflicts. The section-only projection admits ELF objects supported by the existing common header reader and requires a unique DYNAMIC plus bounded linked STRTAB. The conventional named-section printer, an agreement-on-both-roots policy and a runtime-only printer give different answers on concrete files. The previous packet includes a side-by-side execution of those alternatives. The actual AArch64 stored setter and file-rooted removal retain their existing admission conditions, so the print equation on their admitted outputs remains independent of the altered debug fallback. [Original source and IO theorem](../proofs/PrintedPublication.lean) · [Alternative reader outputs](../projection.tsv) · [Upstream C++ query](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1809)

## Replay

Use the same verified 744d research prefix and pinned SDK as the preceding packet. Build the corrected production source using its ordinary Lake project, then provide the concrete product directory.

```sh
python3 ../replay.py --typed-owner --product /path/to/6ee92e90/lean \
  --sdk /path/to/lean-4.29.1 --baseline /path/to/744d-research-replay \
  --out /path/to/new-replay
```

The actual 6ee92e90 binary re-ran the five original-source witness controls. In the four admitted cases, the independently reopened output and subsequently removed file had the same hashes as in the predecessor. The 512-byte declaration still failed source qualification. [Exact command receipts](source-reopens.json) · [Portable source/command runner](../reopen.py)

The ordinary application imports 93 local and external project modules and 28,552 physical lines. The source-qualified publication-and-print theorem imports 143 modules and 31,182 lines. Its executable source qualifier imports 144 modules and 31,246 lines. The correction adds one physical line to each complete measurement. All ten affected research modules reproduced their expected artifacts in a new replay. [Compiler-derived graphs](verification/README.md) · [Replay result](replay-result.json)

## Zero-sized declarations and loader context

A zero PT_DYNAMIC file size does not identify how every loader context will interpret the file. On one runnable APT, the section table says A while the live table at the PT_DYNAMIC virtual address says B. With the full declaration both direct kernel execution and an explicit invocation of the AArch64 dynamic linker select provider B. After changing only p_filesz to zero, the same kernel invocation still selects B. The explicit loader exits 127 before running APT, reporting that the object has no dynamic section. Zeroing p_memsz as well produces the same split. The 6ee92e90 and upstream C++ file printers report A in both zero-size cases. Across the ten zero-size variants, eight distinguish the 6ee92e90 answer from kernel execution. [All 15 executable comparisons](../../runpath-runtime-refinement/aarch64-stored-production/current-removal/composition/original-source/decoy-repeat-set/print-rpath/projected/typed-owner/README.md) · [Identical-byte loader-context results](load-context.json) · [Reproducer](load-context.py)

Glibc 2.39 initializes the kernel-loaded main object's dynamic pointer from the virtual address. Its opened-object reader separately checks the declared file size, and its dynamic-info decoder walks to DT_NULL from a selected pointer. These three source sites explain why the zero-size file cannot have a single unconditional glibc result. [Main object initialization](https://github.com/bminor/glibc/blob/glibc-2.39/elf/rtld.c#L1063) · [Opened-object handling](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1032) · [Dynamic tag interpretation](https://github.com/bminor/glibc/blob/glibc-2.39/elf/get-dynamic-info.h#L41)

The ordinary printer's declared-file policy uses the unique typed section when the unique runtime header declares an empty file extent. This agrees with the pinned C++ answer on the live zero-size conflicting examples. Loading a kernel main program is a separate requested observer. Any future guarantee for that observer must specify the entry context, the actual LOAD mapping, the usable byte range and where the terminating row was read. Neither a section string nor the rest of an enclosing LOAD in general establishes those conditions. Genuine debug-only NOBITS files retain their zero-byte result. No change to the stored writer or zero-size-as-file policy is made on the strength of the native example.
