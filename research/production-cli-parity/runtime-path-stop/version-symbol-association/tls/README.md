# A versioned TLS import survives name checks while its value changes

The client requests the thread-local variable `api@VERS_1`. The two ELF versions in one provider have initial values 35 and 88. Both search directories contain identical provider files. On AArch64, the compiler emits an undefined global `STT_TLS` symbol and an `R_AARCH64_TLSDESC` relocation naming it. Arm defines this relocation in terms of the selected TLS symbol. [Arm ELF AArch64 specification, dynamic relocations](https://github.com/ARM-software/abi-aa/blob/main/aaelf64/aaelf64.rst#dynamic-relocations) · [Client](client.c) · [Provider](provider.c).

| Original version-table placement | Ordinary SET, observed thread-local value | Forced RPATH SET, observed value |
| --- | ---: | ---: |
| Compiler-generated, disjoint | 35 | 35 |
| Runtime version slot overlapping old RPATH tag | **88** | 35 |

Both sources return 35 before editing. All four normal command invocations succeed on ffeeac40. Its relocation scan includes TLSDESC, but `PathVersionNeeds.imported` drops the selected TLS symbol because its type is 6. The published RUNPATH output passes its complete checker even though the loader observes a different TLS initializer. This falsifies a claim covering all versioned imports. The previous function case exercises type 2. [Exact calls, symbol and output hashes](ffee.json) · [Function comparison](../ordinary-overlap/README.md).

To replay on AArch64 Linux, run `python3 replay.py /path/to/editor /new/output-directory`. The script obtains the TLS symbol ordinal and version-name assignments from the ELF, then aliases just the relevant halfword with the tag. It runs each native client in a fresh process. On the recorded binary, applying the parent directory's `alias-tail.py` to `overlap.so` and `set-overlap.so` restores 35, passes the emitted-file checker, and remains byte-identical after the same ordinary command. That ten-byte placement is a feasible result for this source. [Replay](replay.py) · [Construction](../alias-tail.py).
