# Typed section selection on absent and zero-sized PT_DYNAMIC

The 6ee92e90 printer now reports B from the unique file-backed SHT_DYNAMIC even when an unrelated section named `.dynamic` has type SHT_NOBITS. Two typed SHT_DYNAMIC sections make the command refuse. Reversing the physical order of the empty named section and the typed section preserves both outcomes. The earlier 3deda9ab printer returned success with zero bytes in all four cases. These controls include the root's original four SHA-pinned inputs, their zero-file-size PT_DYNAMIC counterparts and the files with reversed section order. [Exact calls and source hashes](owners.json.gz)

The genuine GNU objcopy `--only-keep-debug` output still prints zero bytes. Adding an independently linked file-backed SHT_DYNAMIC and string pool to that debug file yields B followed by LF. Adding a second typed declaration yields the ambiguity error. Both mutations preserve the original empty PT_DYNAMIC and named SHT_NOBITS declarations.

On the 29 owner and flag controls, the successor produced the same status and stdout under all nine tested forms. These cover both orders of force and print, each additional inert modifier and two combined forms that publish to a separate file. Both explicit-output forms copied the input on success and preserved the destination sentinel on refusal. The earlier 3deda9ab printer diverged from its own unmodified print on 96 calls. Both physical tag orders continue to prefer the selected RUNPATH when force is present.

All case records for the 46 earlier normal comparisons and 225 earlier form comparisons agree with the previous candidate, including normal command readback and actual glibc provider observations. The new four-binary matrix made 1,044 calls. Its successor executable was copied after the native build completed, then both copies hashed to `24929cc54d8feae9ba17962fcdcc8b39aa8015dc8ace041118dbfc9ef9c1ffb6`. [Repeated checks](repeated.json)

## A zero declared program extent can still influence glibc

On a runnable AArch64 APT with distinguishable section and program DYNAMIC rows, changing only PT_DYNAMIC.p_filesz from 592 to zero makes 6ee92e90 print the section’s A. Glibc still uses the LOAD-backed DYNAMIC bytes and initializes B's provider, reporting APT 8.6.4. Zeroing p_memsz as well gives the same native result. With the original declarations, the printer reports B and glibc chooses B.

The reciprocal section-only and runtime-only path rows, and a file with SHT_NOBITS but a physically active runtime path, also disagree after the extent goes to zero. The same-origin, same-spelling control agrees for both zero-size choices. All 15 native executions succeeded. Eight of the ten zero-size variants distinguish the printer from the running consumer. The prior 44 agreements were measured on a separate set. [Direct ordinary printers, loaded providers and program statuses](zero-apt.json.gz)

## Replay

Generate the frozen APT matrix and the preceding packet's symbol-less section controls and genuine objcopy file first. These scripts take absolute paths and create fresh output directories. The first script reproduces all four original root SHA values from the previously generated 576-byte linked-B ELF. The second script uses the native APT provider directories prepared by the original print matrix.

```sh
python3 owners.py --special "$SECTION_CASES" --fixtures "$PRINT_CASES" --old "$CLI744" --prior "$CLI3DED" --current "$CLI6EE" --cpp "$UPSTREAM" --out "$OUT/owners"
gzip -dc owners.json.gz | cmp - "$OUT/owners/results.json"
python3 zero-apt.py --fixtures "$PRINT_CASES" --old "$CLI744" --prior "$CLI3DED" --current "$CLI6EE" --cpp "$UPSTREAM" --out "$OUT/zero-apt"
gzip -dc zero-apt.json.gz | cmp - "$OUT/zero-apt/results.json"
```
