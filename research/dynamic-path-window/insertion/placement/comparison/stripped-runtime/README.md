# Real stripped AArch64 runtime-role control

The previously SYMTAB-rejected `/usr/bin/true` accepts a harmless RUNPATH edit by the frozen production CLI and executes successfully before and after. It has runtime DYNAMIC/GOT roles despite having no full static SYMTAB. Its GOT[0] file word is **zero**, not the DYNAMIC address.

The fixed input is Ubuntu `coreutils 9.4-3ubuntu6.3 arm64`, SHA `a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88`. This is the original installed input from the six-input ecological check, not the engineered `a471` fixture. [provenance.json](provenance.json) records the package query and tool identity.

| Observation derived without SHT/SYMTAB | Before | After |
| --- | --- | --- |
| Unique PT_DYNAMIC virtual/file offset | 130144 / 64608 | same |
| PT_DYNAMIC file/memory size | 512 / 512 | same |
| DT_PLTGOT virtual address | 130656 | same |
| Unique file-backed LOAD mapping of first 24 GOT bytes | LOAD 3, file 65120 | same |
| First three GOT file words | `[0,0,0]` | same |
| Declared GNU_RELRO contains these 24 bytes | yes | yes |
| NEEDED strings | libc.so.6; ld-linux-aarch64.so.1 | same |
| Requested RUNPATH | absent | private empty directory |

The Python observer starts with actual ELF64LE program headers, selects PT_DYNAMIC, verifies its complete file mapping, reads rows through the first DT_NULL, selects DT_PLTGOT and maps its first 24 bytes through one containing file-backed LOAD. It also reads NEEDED and paths through the runtime DT_STRTAB/DT_STRSZ mapping. No `_DYNAMIC` symbol, GOT[0] equality, section name or static-table election supplies these roles. Only afterward does a separate SHT cross-check confirm `.dynamic`/`.got` coordinates and zero SHT_SYMTAB versus one SHT_DYNSYM. The interval fact about the declared RELRO is not a proof of temporal loader protection; the file words are not claimed to equal post-relocation process memory.

## Actual safe native control

Frozen production source commit `ce64dc3b741ade614bc5037676c8dd1ff705bb61`, executable SHA `025b242ae50cf413cc510885188f7ea2c6bd814891b72fd4708bb7d2a2b91b57`, edited a private copy with:

```sh
patchelf-ce64dc3 --set-rpath /tmp/patchelf-stripped-true-runtime/empty-library-directory edited-true
```

The directory was newly created, empty, and remained empty. Input and original copy hashes stayed unchanged. Output SHA is `62b5af4ca84c2854293e247ff638cee3a11544b68fa13fa617bebf2986f1c107`; output remains 67792 bytes and lacks static SYMTAB. Before and after, both no arguments and `--version` exited 0 with identical stdout and empty stderr. Native execution used only these pinned benign temporary true copies on the AArch64 host, with an explicit minimal environment and 15-second subprocess timeout. [native-report.json](native-report.json) preserves the actual commands, stdout, complete program rows and dynamic rows, hashes and decoding results.

This is finite operation evidence, not a Lean useful-success theorem or universal ABI/loader proof. It shows that the previous static role-election failure is not itself evidence that this particular safe edit cannot work. Runtime-based referent and protection support still need an explicit supported contract; removing the static guard alone would not supply that contract.

## Portable replay

```sh
python3 replay.py --input /path/to/hash-identical-true \
  --tool /path/to/hash-identical-ce64dc3-patchelf \
  --out /new/private/result-directory --native
```

Without `--native`, the script only copies, edits and observes bytes. With it, it requires an AArch64 host and runs only the hash-pinned benign copies. No toolchain or Lean build is required for this control. The RUNPATH uses the newly allocated output directory, so a different `--out` changes that request string and therefore the output digest; the actual historical request/hash remain pinned in the report. The script asserts exact requested path, unchanged NEEDED strings, continued absence of full SYMTAB, identical native results and unchanged original hash. It does not call the Useful313 qualifier or claim that it admits the input. No original, admission guard or shared source was modified.
