# Header diagnostics on GNU packaging inputs

One total `Header.check` can report the upstream error on ordinary build products and preserve the editor's exact admission domain. The candidate replaces `identified` and the nested admission check. It checks the minimum header length, four magic bytes, version, class, byte order, class-specific length and executable/shared-object type. A Lean theorem compares the old and new public success result on **every** byte array. GNU C++ itself selects little-endian only for ELFDATA2LSB; the Lean reader explicitly rejects other unsupported encodings. This comparison makes no general claim about equivalence to the C++ validator or about every rejection message. [Candidate](header.patch) · [Domain theorem](domain.lean.inc) · [C++ class dispatch](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L224-L246) · [C++ constructor](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L285-L303)

| Genuine input | Selected Lean | C++ and the candidate |
|---|---|---|
| GCC ET_REL object | expected an executable or shared object | wrong ELF type |
| Normal ar containing the object | invalid ELF identification | not an ELF executable |
| Empty normal ar, 8 bytes | invalid ELF identification | missing ELF header |
| GNU linker script, 19 bytes | invalid ELF identification | missing ELF header |
| Same script with a comment, 108 bytes | invalid ELF identification | not an ELF executable |

Both scripts really link a working consumer against the archive. The early diagnostics distinguish which ELF condition failed. They do not identify the alternative packaging format. Each editor ran four commands on all five inputs, covering path and OS ABI queries and their query-plus-edit forms. Each refusal emitted empty stdout and preserved both source and pre-existing mode-0640 destination. On a normal ET_EXEC and a PIE, the same RUNPATH edit printed the original path and changed the running provider's result from 11 to 29. A separate OS ABI edit changed exactly byte 7 for both programs and a GNU shared library. [Inputs, commands and file assertions](check.py) · [Observed diagnostics](results.log)

The C++ file loop opens and reads one file, classifies it, constructs the matching ELF reader, and then prints/edits/publishes. A global `--output`/multi-input error precedes even a missing first input. On three inputs, an earlier OS ABI print and write survive a later archive refusal; the third file remains untouched. A bad OS ABI spelling on an ET_REL file yields the ELF-type error before the spelling is interpreted. With `--debug`, the OS ABI query logs its patching line before the file error. The path query suppresses that line. The tests check both IO streams and retained files on all three binaries. [Upstream file IO](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L188-L214) · [File loop and publication](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3038-L3062) · [Global option priority](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L3280-L3293)

**Cost.** On product `1f43e6e48`, Header falls from 383 to 380 physical lines. The 17-module Main closure falls from 3,672 to 3,669; including the same 665 product-proof lines and 451 client lines gives 4,785 instead of 4,788. The optional comparison theorem is five source lines, outside the product. The four Header OS ABI theorems keep their types; the nineteen registered names include the public original-source `OSAbi.changed`. A historical `OneInput.typeWord` proof unfolded the former nested test. The active release had already removed that proof via `modes.patch`; it contributes no current saving. [Baseline and proof profile](../shared-path-inventory/no-clobber/qualified/shared/nodeflib/README.md) · [Historical removal](../layout-options/debug/package-search/proofs/modes.patch) · [Proof check](proofs.py)

Apply `header.patch` (SHA-256 `78dcd7eaa95ddf9ccfbb9dc9a6c598380122348e44f3ce79c57698c64537e93c`) at an export of the selected source. In `editor`, use the repository's Lean 4.36.0-rc2 to build `patchelf Editor.DynamicPrefixProof Editor.TerminalRow Editor.SearchPath.FirstProvider`. The candidate Header source hashes to `cc4512258bafbb626203131303ad7df9e96a1c380b2d27c744b1919e8b49dd15`; candidate native `ac8814dc617f639fdc3154fb9b092c45acffd66e319ab7b4490437f8a466038f`, base native `7191196aa27d03d6558fcc61a92210c07d164ac556e6dd1fb9421fe26c1d33f1`. On AArch64 GNU/Linux run the commands below. The C++ executable here was built from `2b4b49d36` and hashed to `6bba297c0a6c95e2f721f4b50482122f5c5fd395e1218f8e4886c9186fc8a5c3`.

```sh
python3 check.py "$CPP" "$SELECTED" "$EDITOR/.lake/build/bin/patchelf"
python3 admission.py "$EDITOR"
python3 -B proofs.py "$EDITOR/.lake/build/lib/lean"
```
