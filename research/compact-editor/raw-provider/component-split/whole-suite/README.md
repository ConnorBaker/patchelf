# Whole editor under Lean 4.36.0-rc2

Across 147 ordinary invocations on identical files, the core splitter and the selected 4.29.1 editor agreed on status, stdout, stderr, emitted bytes and permissions. Upstream’s eager-linking guest printed 42 after each edit. Seed 2085591 gave 25 passing cases and eight skips before editing. Each of three full Automake runs restored the same original fixtures. C++ passed 65, failed zero and skipped ten. Both Lean editors passed 52, failed 13 and skipped ten, with identical named verdicts. Automake counts the same successful empty-note script twice across its 75 entries. [Case transcripts and matched comparisons](receipt.json.gz) · [Upstream guest and oracle](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/property-rewrite.sh)

The maintained entry passed with 578 candidate calls, 342 independently compiled C++ calls, 236 readelf calls and ten NAR scans. Its four guest interpreters ran 98 processes, including 33 i386, 29 ARMhf, 20 Arm big-endian and 16 AArch64 big-endian. An installed-input supplement executed Nix hello and Conda zstd after short and long interpreter changes. The named section, PT_INTERP, public print, program output and six NAR scans including the originals agreed. The DEBUG-edited Conda zstd DSO matched the previously recorded file byte for byte, reported version 10507 and round-tripped 15,000 bytes. [Maintained entry](../../../../../editor/tests/comparison.py) · [Installed package controls](installed.py) · [Source, input and tool hashes](receipt.json.gz)

Two saved inputs from another seed distinguish both Lean editors from upstream. For SET on case 16 and ADD on case 17, C++ returned the exact requested SET path and the original path with the requested suffix respectively. The Lean editors both diagnosed disagreement of the original mapped header and PHT and preserved an existing destination’s bytes and mode 0640. These operations fail before component splitting. [Replay using fresh public reads](limits.py) · [Input files and four-way trials](../README.md)

A cold build reproduced the selected 7dbec484b executable, SHA-256 `68f31e0690665445e89d584c5a2c3c79913b6cfbac7e2c6643e07f2372a04e74`. The RC executable had SHA-256 `b893a7a7622e848aec20f033eaac31d60b5fba702b3dfb77ddfa4135f22389e6`. Reconstructing its sources from d551bde9a and the splitter and compiler adaptations reproduced all 19 project-source hashes. The two Git parents have identical implementation sources. The library expression saves three ordinary Lean lines and removes a premise about parsing the original path. Longer path-list timings and whole native size remain costs for adoption. [Source reconstruction, laws and comparable timings](../README.md)

## Reproduction

Run the supplied script with the pinned product binaries and a fresh directory for logs.

```sh
./official.sh /path/to/upstream-repo /path/to/selected /path/to/candidate /path/to/new-logs
```

For the maintained suite, put GNU binutils and the ARMhf assembler/linker on PATH. Set `QEMU_I386`, `QEMU_ARM`, `QEMU_ARMEB`, `QEMU_AARCH64_BE`, `I386_SYSROOT`, `ARMHF_SYSROOT`, `ARMHF_LOADER`, `CLANG` and `LD_LLD` to the guest sysroots and tools. This run used QEMU 11.1.2 and Debian cross glibc 2.39-0ubuntu8cross1. The runner requires the recorded guest and NAR counts. The installed checks additionally need the pinned Nix and Conda files. [Scanner instructions](../../../../../editor/README.md)

```sh
python3 -B maintained.py /path/to/candidate /path/to/nar-scanner counts.json
python3 -B installed.py /path/to/candidate /path/to/nar-scanner
python3 -B limits.py /path/to/cpp /path/to/selected /path/to/candidate
```

For this historical pure-split run use the maintained entry from 4bfac0f9f. The subsequent raw-byte release added a non-UTF-8 package to the maintained entry. That new case distinguishes the two executables. [Expanded maintained suite](../../raw-open/whole-suite/README.md)
