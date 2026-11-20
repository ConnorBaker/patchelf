# A runtime data read with a nominal NOBITS owner

The AArch64 DSO exports a one-byte object through its mapped DT_SYMTAB. Its section DYNSYM describes a function. glibc resolves the name `stub` and reads byte 105 at offset 39 from the runtime string pool in every source below. The three added, synthetic owners describe the same virtual address, file offset and extent. The loader mappings and symbol value, size, and name are identical. The editing command receives the counted operand `/p\0tail\xff`. [Generator and command](replay.py) · [Native reader](../dynamic-owner.c)

| Nominal owner of the runtime symbol | c49d2ae8 normal CLI, both modes |
| --- | --- |
| Original allocated STRTAB | Succeeds, cursor +39 and byte 105 |
| Additional allocated PROGBITS | Final section-overlap validation refuses |
| Additional allocated NOBITS | Succeeds, cursor +39 and byte 112 |
| Additional unallocated PROGBITS | Succeeds, cursor −97 and byte 105 |

On the NOBITS source, index 40 in the original string pool can hold the complete counted spelling and terminator. Assigning 40 to both path roles produces the requested glibc path and retains the actual byte 105 at +39. The normal CLI accepts both constructed witnesses and reissues each byte-for-byte. This establishes feasibility on that source. It also isolates the harmful decision: suppressing a mapped byte read because the linked section contributes no file bytes. File overlap validation explains the separate PROGBITS refusal. [Source/output hashes, diagnostics and witnesses](c49d2ae8.json)

A linked symbol’s nominal file contribution can be empty. To ask what an application initially reads at a runtime symbol, obtain the symbol's virtual extent from its runtime table and interpret it through the elected LOAD mappings. Comparing the symbol's address relative to DT_STRTAB asks an additional question. These tests use a synthetic overlapping declaration and actual glibc; they do not establish general ELF validity for those files. Run `python3 replay.py /absolute/path/to/patchelf /new/output/directory` on AArch64 GNU/Linux. The generator checks the archived source digest.
