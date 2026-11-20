# RUNPATH set and standalone removal on an unusual counted relative relocation

The pinned AArch64 apt has four relocations in its DT_RELACOUNT prefix. Its first ELF64 Rela is at file offset 4104 and has r_offset 130000, type R_AARCH64_RELATIVE (1027), symbol zero and addend 6672. Replacing only the four-byte symbol ordinal with 2147483646 preserves the output and exit status of apt --version under the local AArch64 loader. The ordinary three-placement RUNPATH setter and the standalone remover both succeed on this input. Each output independently executes and prints the same version line. The [public composition theorem](sources/RunThenRemove.lean) restores its registered ELF observations. Its conclusion excludes relocation row meaning and native execution. These runs supply finite evidence for this particular input.

| AArch64 apt bytes | SHA-256 |
|---|---|
| Original | 83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01 |
| Changed counted RELATIVE | b3a4ef5fcc6eacf6e223255f1c74f36981d52cbdebe15001e52fdc4877b4679c |
| After setting literal $ORIGIN/lib | 06396b75cec1f2fcfdd58e61afcecc7da655e5a4a8072fac1e8a6aecc2656b7e |
| After removal from the preceding bytes | a62356770383e853c3f77d6035de65d4578e113f51101c876e7c719b1b804cc4 |

To reproduce, start with the exact original hash above. Copy it into a new directory and write FE FF FF 7F at offsets 4116 through 4119 in that copy. Use the [ordinary CLI invocation](README.md#build-direct-execution-and-checks) with the modified copy, literal `$ORIGIN/lib`, and two distinct new destinations. Make the emitted copies executable and run each with `--version` on the same AArch64 host. All three exited zero with stdout `apt 2.8.4 (arm64)` plus newline and empty stderr.

The counted prefix selects a specific loader operation. glibc's AArch64 relative fast path stores the load address plus addend. Outside that prefix the versioned eager loop can read a VERSYM cell indexed by the ordinal before it invokes the machine-specific evaluator. A type-based symbol-name projection describes the value equation. Stronger loader-read preservation requires the dispatch phase, count, and version table as inputs. [glibc 2.39 relocation dispatch](https://github.com/bminor/glibc/blob/glibc-2.39/elf/do-rel.h) · [AArch64 relative operation](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/aarch64/dl-machine.h#L274-L280) · [Independent native relocation controls](../relocation-choice-independent/README.md)
