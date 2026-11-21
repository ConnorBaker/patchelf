# Standalone foreign interpreter placement

The ordinary longer `--set-interpreter` request succeeds on all four archived foreign executables at `f1764a1f9076585faef6dd95711f75fddc21c467`. It copies exactly the counted pathname and a terminating NUL to the tail of the interpreter's original readable LOAD, transports the old section symbol and updates the existing PT_INTERP and section declarations. It leaves .dynamic and .dynstr contents byte-identical. The same section/segment movement, symbol-owner transport, backing insertion and mapped-page geometry support the existing compound writer. The previous MIPS grouped interpreter-plus-forced-path refusal remains an open interaction on this cut.

| Original | Old interpreter file offset | New offset | File bytes after SET | Source of backing |
|---|---:|---:|---:|---|
| Versioned MIPS executable | 404 | 2,008 | 71,420 | Existing gap |
| i386 executable | 308 | 1,336 | 11,424 | Aligned insertion |
| armhf executable | 308 | 1,048 | 40,219 | Aligned insertion |
| s390 executable | 308 | 1,784 | 11,404 | Aligned insertion |

Linux opens the file pathname at PT_INTERP.p_offset. Glibc also uses the address in the active program header to register the loader's name. Both locations and the named section select the full new payload on all four files. The new reader checks the main program's PHT origin and ordered LOAD mapping in each admitted 4/8/16/32/64 KiB world; it preserves each originally admitted page size. An initial exact-list comparison rejected i386 and s390 unnecessarily: the aligned shift added supported page sizes. [Linux program loader](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c) · [glibc loader registration](https://github.com/bminor/glibc/blob/glibc-2.39/elf/rtld.c#L1069-L1079)

On MIPS the requested `/packages/relocated/toolchain/lib/ld.so.1` names the real glibc loader in the staged prefix. The normal edited file and relocated installation both returned 46. Removing only the selected alias made startup return 255; restoring it returned 46. Separate controls retain the old spelling under `--no-clobber-old-sections` and preserve the complete counted bytes from an argument file containing NUL and FF. The section/kernel pathname ends at the first NUL. [Raw observations and negative controls](selected.json)

## Source resources and limits

The original source and request elect one interpreter segment, its matching section, shared original offset/address/extent, a compatible physical address, requested alignment and exclusive permission on the old interpreter location. The [source theorem](SourceMove.lean) derives the exact output of `interpreterMove`, including selected section, file/virtual location and the counted payload, directly from those original conditions. Its only axioms are `propext` and `Quot.sound`. The subsequent allocator also requires a readable file-backed LOAD without a zero-fill tail, bounded nominal and page-rounded capacity, a source gap or unsplit aligned backing insertion, supported symbol ownership, and compatible independent program payloads. The current theorem ends at the shared move selection. General source-to-complete-CLI success and all output predicates are open; the four concrete initial resources and final file effects are recorded separately.

Unknown program payloads watching unchanged LOAD flag bytes permit publication. Watching the changing p_filesz instead refuses and preserves the existing destination. A distinct original program can also consume the address of the proposed tail. On the rejected pre-guard trial, physical insertion preserved the four file bytes `DATA` at shifted offset 0x107d8 while the original program VA 0x4007d8 changed from `DATA` to `/pac`. The selected source guard excludes independently declared virtual program extents intersecting the new tail or scrubbed old interpreter. The equal `/pac` overlap also refuses, exhibiting a conservative realization restriction. Disagreement between original interpreter section and segment VAs refuses. Unknown clients with addresses absent from the registered ELF declarations are outside this profile.

## Build and replay

The literal production Patchelf.Main ran under Lean 4.29.1 bytecode on a current, source-reverse checked graph. The [binding ledger](bindings.json.gz) rehashed all 107 project/Cli source files against their Git revisions, every olean and IR, 275 direct compiler imports and 2,022 transitive imports. The normal executable cone contains 105 project sources, 29,954 physical and 26,878 nonblank lines plus the same two Cli modules. This adds 100 physical and 94 nonblank lines over 67896975. The 25-line optional move proof is separate. This packet records no new native build or broad suite.

The [30-command results](commands.json.gz) use the unchanged standalone/combined/upstream generator from `b20e0846754d5845b55a7b72d8dce39ccdc0252b:research/production-cli-parity/option-reachability-67896975/interpreter.py`. Comparing the old and new Lean results, all earlier successes produce the exact same file. The previously unsuccessful standalone edits on MIPS, armhf, i386 and s390 now succeed. Run the same two portable scripts against a normal source-built executable:

```sh
git -C "$REPO" show b20e0846754d5845b55a7b72d8dce39ccdc0252b:research/production-cli-parity/option-reachability-67896975/interpreter.py > interpreter.py
python3 interpreter.py "$REPO" "$EDITOR" "$CPP" "$QEMU_MIPSEL" "$MIPS_SYSROOT" commands.json
python3 retained.py --repo "$REPO" --editor "$EDITOR" --qemu "$QEMU_MIPSEL" --sysroot "$MIPS_SYSROOT" --out selected.json
```

The VM's argument-file control loads the production POSIX implementation and its generated `readArgumentFile___boxed` wrapper from the exact FlagArgs C module. A first VM invocation without the generated wrapper failed to resolve that symbol. The ordinary native does not require a VM shim. The baseline 678 native, upstream source, fixtures and loader versions are pinned in the generator's predecessor receipt.
