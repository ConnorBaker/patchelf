# Original source through the actual RUNPATH command

On the pinned native AArch64 stored family, the ordinary Lean entry `main ["--set-rpath", word, "--output", dest, "input.elf"]` performs the write established by the original-source certificate. The operand is the exact byte array acquired by the real process/response-file resolver. The proof establishes the requested RUNPATH and retained ordered nonpath references and declared dynamic-symbol names on the emitted ELF. It also establishes native parse/validation and relocation retention before the normal publication guards. [Public source theorem](OriginalNativeMain.lean) · [Original source and ELF model](../README.md).

The actual argument parser reverses the order of option values in the record, records the input pathname and takes its debug setting from the environment. The shared file adapter now uses that record layout and accepts the actual debug value. The ingress uses the existing parser bridge and original ordinary command action, including logging, reading, catching errors, writing the output, setting its execute permission when newly created, and any symbol warning. The source theorem derives the pure guard facts supplied to that bridge. [Shared argument-layout delta](NativeSetFile.patch) · [Actual argv/parser/main equation](NativeSetIngress.lean).

The theorem has a fixed input pathname `input.elf`, a nonempty output name not beginning with `@`, an actual successful operand resolution, and the existing condition that a successful file read when reached yields the qualified original bytes. The right-hand IO action retains real error outcomes. It does not assert successful filesystem access for every process world. The ELF/source assumptions, including the original native no-cache condition, are unchanged from the [file-write theorem](../OriginalNativeSet.lean).

The matched full theorem reaches 121 project modules, 28,311 physical and 25,377 nonblank lines. The file-write theorem reaches 113, 27,928 and 25,025. Both include a further two external CLI-library modules (1,778 physical lines). The production application's source remains 90 project modules and 26,458 physical lines plus the same CLI package. This adds 383 project lines at the strong, ordinary consumer. Five local modules account for 132 audited owned declarations using the three standard axioms. [Compiler graph](closure.json.gz) · [Sources and compiler facet hashes](verification.json).

## An actual path-byte and provider distinction

One source ELF contains the already allocated paths with byte encodings `76 ff` and `76 ef bf bd`. The original certificate admits each independently. The native linker resolves an actual direct dependency from the respective directory. Each contains an installed ABI-compatible `libgcc_s.so.1` copy with a different appended marker and file digest. The two responses returning apt version 2.8.4 therefore exercise different provider files. The trace is from glibc's elected file list via `LD_TRACE_LOADED_OBJECTS`. [Generator and runner](argv.py) · [Readings, output and provider digests](commands.json).

| Original request | Source qualifier | Actual 9796 command | Observed loaded provider path |
|---|---|---|---|
| literal bytes `76 ff`, or `@file` containing them | admits index 1667 | succeeds, identical output for both forms | `76 ff 2f` followed by `libgcc_s.so.1` |
| literal bytes `76 ef bf bd`, or `@file` containing them | admits index 1674 | succeeds, identical output for both forms | `76 ef bf bd 2f` followed by `libgcc_s.so.1` |
| absent spelling, or counted `76 ff 00` followed by more bytes | refuses | refuses, existing destination unchanged | no new file |

The source has a renamed, genuinely linked string table. Upstream C++ at 2b4b49d3 refuses both positive literal requests because it cannot find a section named `.dynstr`. For this fixture it creates no destination. A source may fall outside this stored-only family while another layout strategy succeeds on a different file.

## Replay

Rebuild the [original file-write source packet](../README.md) first. Use the same pinned production and research roots. The replay checks every new public compiler artifact, including the private/server/IR facets of the opaque string-pattern module. The source probe is evaluated separately from the production `main` so it can inspect original qualifier input without introducing another global `main`.

```sh
python3 rebuild.py --proofs "$NATIVE_SOURCE_PROOFS" --four "$ORIGINAL_9796_LIBRARY" \
  --production "$PRODUCTION_LIBRARY" --cli-library "$CLI_LIBRARY" \
  --lean "$LEAN" --out "$MAIN_PROOFS"
export LEAN_PATH="$MAIN_PROOFS:$NATIVE_SOURCE_PROOFS:$ORIGINAL_9796_LIBRARY:$PRODUCTION_LIBRARY:$CLI_LIBRARY"
python3 argv.py --binary "$PATCHELF9796" --cpp "$UPSTREAM_2B4" --source "$INPUTS/baseline" \
  --lean "$LEAN" --witness "$MAIN_PROOFS/MainSourceProbe.lean" \
  --provider /lib/aarch64-linux-gnu/libgcc_s.so.1 --out "$FRESH_DIR"
```
