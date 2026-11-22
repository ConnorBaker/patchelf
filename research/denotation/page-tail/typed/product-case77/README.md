# Ordinary RPATH growth with both ET_DYN loading contexts

Test-only object `1392e3b13cc1d05fcb41642f1e17659d2953ad84` descends from product `cd612d0a3`. Its runtime sources are unchanged. Case 77 uses GNU as and ld.bfd to generate a stripped AArch64 ET_DYN that is both directly executable and loadable as a DSO. The sampled byte is an exported one-byte BSS object at offset 0x800 within the initial 4 KiB LOAD page. A read-only executable LOAD leaves Linux exec observing the source file byte 53 at this address, while glibc dlopen observes zero. Making that same LOAD writable changes the exec value to zero. The fixture is generated from 13 assembly and 13 linker-script lines. [Original consumer investigation](../README.md) · [Complete product patch](case77.patch.gz)

Each case first validates and executes its original, edits a distinct destination using the ordinary growing forced RPATH, validates the output, checks the actual DT_RPATH through GNU readelf, and executes and loads the output in separate processes. The source SHA must remain unchanged. Target evaluation specifies the pathname and both returned bytes. Layout, PHT flags and unused tail bytes can change where those results permit. The profile is little-endian AArch64 Linux/glibc with 4 KiB pages and native GNU tools.

| Original LOAD flags | Original exec / dlopen | Selected 7a output | Pinned upstream output |
| --- | --- | --- | --- |
| RX | 53 / 0 | 0 / 0 | 53 / 0 |
| RWX | 0 / 0 | 0 / 0 | 0 / 0 |

All four ordinary edits returned success, set the requested RPATH and passed the actual Lean validator. The selected executable therefore fails the mandatory RX case. The upstream comparison used C++ for each edit and the selected Lean validator for the two validity calls, since C++ does not provide that subcommand. The analyzer ran on Linux 7.0.0-1025-nvidia, glibc 2.39 and GNU binutils 2.42. [Source and output hashes and observed values](results.json)

Run `PATCHELF_BIN=/absolute/editor sh lean/tests/cases/77-cli-rpath-main-shared-tail.sh` from the test commit. This is an intentionally failing product baseline until a succeeding producer is verified.
