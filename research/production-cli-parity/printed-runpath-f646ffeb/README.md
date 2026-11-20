# Counted search paths and separate-debug files on f646ffeb

The production executable at `f646ffebd70632f1b4aa2fd76d0889406eeb2caf` satisfied the requested path mode and bytes in all 24 ordinary setters and their 24 repeats. Every repeat produced the identical file. The linked string-table slot held the complete operand and its terminator. Glibc read the requested prefix through its first NUL and the requested tag from the loaded DYNAMIC. Both readings matter because either declaration can have a different backing. [Ordinary observations](ordinary.json.gz) · [Source and binary provenance](provenance.json.gz)

Four callable AArch64 DSOs independently vary whether the linked and mapped DYNAMIC contains a path row. Each received three counted response-file operands in default and forced modes. The NUL was first, internal, or immediately after a spelling already visible to the loader. Each edited DSO still opened, returned from its exported stub, and retained the original section-symbol displacements. The stub has a void return type. [Sources and bounded readers](../runtime-path-stop/counted-path-request/README.md) · [Normal command runner](counted.py)

| Editor and action | Calls returning success | Selected linked bytes correct | Glibc tag and C string correct | Full counted bytes also present in mapped pool |
| --- | ---: | ---: | ---: | ---: |
| Upstream 2b4b49d, first edit | 24/24 | 24 | 14 | 14 |
| Upstream, second edit | 24/24 | 24 | 12 | 12 |
| ba409658, first edit | 3/24 | 3 | 3 | 2 |
| ba409658, repeat after successful first edit | 0/3 | 0 | 0 | 0 |
| f646ffeb, first edit | 24/24 | 24 | 24 | 23 |
| f646ffeb, second edit | 24/24 | 24 | 24 | 23 |

The optional counted read from mapped memory stops at the declared DT_STRSZ on the mapped-only input in default mode with the already visible spelling. Glibc sees its terminating NUL there. The suffix after this NUL remains available in the linked slot. [Upstream results](cpp.json.gz) · [Predecessor results](predecessor.json.gz) · [Per-case comparison](summary.json.gz)

All 48 combinations with a Linux OSABI change set EI_OSABI to 3 and satisfied both path observations. For all 48 combinations with a print, stdout contained the original visible path and reopening showed the requested path. Argument order varied within each pair. In these four mixed cohorts the extra mapped counted bytes were present in every case. All four invalid OSABI compounds returned an error and preserved a preexisting destination. [Commands, stdout and physical reads](ordinary.json.gz)

## Official and repository suites

The AArch64 host ran every upstream script in the original inventory. There were 65 passes, zero failures and nine skips. The tracked Lean repository suite had 79 passes, zero failures and one linker-dependent skip. Each individual verdict matched ba409658. The property script completed its 25 required successes with six skips in 31 attempts under seed 20261119. Literal invalid-elf ran as the 74th script in its separate fixture directory. The earlier 52 compound command records differed only for the setter and print-plus-set on the APT debug companion. Both now publish the original file. ABI and foreign raw-print observations matched the predecessor. [Complete individual verdicts and supplemental controls](receipt.json.gz) · [Baseline and platform scope](../printed-runpath-ba409658/README.md)

## Two copies in the same pool

Each second-stage source had two complete copies of the operand in the linked pool. Another copy was present in the file trailer. In half the sources, changing one byte just after the first NUL corrupted only the addressed copy. The linked index, glibc C string, and printed prefix still matched the controls. All 24 true inputs produced ordinary byte identities. All 24 decoys produced changed outputs with the exact addressed bytes, correct native read and prefix. A whole-file search, or a search of the whole linked pool, would have accepted the original decoys. The constructive fixture transports each original section symbol to its section's new address. [Constructed sources](make-decoys.py) · [Independent reader and CLI replay](decoy.py) · [48 results](decoys.json.gz)

## Debug data and source execution

On a genuine objcopy debug companion, printing returned empty stdout. Plain, raw and print-plus-set edits and removal produced the identical file. Compounding either setter or remover with Linux OSABI changed exactly byte 7. On the live DSO with only its named DYNAMIC section changed to NOBITS, printing yielded the actual `/original/lib`. The setters and removers refused with the original destination intact. The print-plus-write diagnostics retained the preceding stdout. [Source generator and native-control description](../printed-runpath-ba409658/README.md) · [Measured commands](ordinary.json.gz)

Four ordinary `Patchelf.Main` interpreter executions agreed with the linked executable on exit code, stdout, stderr and output SHA-256. They cover debug removal, mapped-only already-visible text, leading-NUL forced RPATH and an internal NUL combined with OSABI. The interpreter loaded the boxed argument-file reader from the release's original generated FlagArgs and POSIX objects. The complete native build finished 227 jobs and recorded 6,459 source and dependency bindings. [Interpreter runner](source-replay.py) · [Source and binary observations](source.json.gz) · [Pins](provenance.json.gz)

## Reproduction

Use the four sorted fixtures and compiler inputs pinned in the counted-path packet at `d04c50a6b4ca6bd3a53de234921929f6ef73b442`. Build its `read.c` and `stub.c`, and the glibc path observer, with `cc -O2 -Wall -Wextra -Werror SOURCE -ldl -o OUTPUT`. Generate the real debug companion and the live DYNAMIC-NOBITS source with the preceding debug packet. The scripts require separate fresh output directories and absolute paths. The stored JSON includes input, target, compiler-artifact and binary digests. [Counted fixtures](../runtime-path-stop/counted-path-request/README.md) · [Link-map path observer](../runtime-path-stop/public-symbol-choice/mapped-paths/path.c) · [Debug generator](../printed-runpath-ba409658/debug-sources.py)

```sh
python3 counted.py --editor "$editor" --sources "$sorted" --reader "$read" --stub "$stub" \
  --path "$path_observer" --seed-debug "$debug/answer.debug" --seed-live "$debug/dynamic-named.so" --out "$results"
python3 make-decoys.py --construct "$counted_packet/construct.py" --sources "$sorted" --out "$true_sources"
python3 decoy.py --editor "$editor" --reader "$read" --sources "$true_sources" --out "$decoy_results"
python3 source-replay.py --native-dir "$native_dir" --sdk "$lean" --sources "$sorted" \
  --out "$source_results" --debug "$debug/answer.debug" --lean-main "$PWD/FlagRunner.lean"
```
