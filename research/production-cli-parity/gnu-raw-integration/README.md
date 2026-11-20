# GNU version definitions and byte-valued search paths

On the AArch64 host, integration commit `f6bdbdead72f0ea1762bab0fcfbb222306a254ed` preserved a real exported symbol version while shrinking a search path whose surviving directory name contained byte `ff`. The native loader's `dlvsym("exported", "VER_ALIAS")` returned a callable function producing 46 before and after the edit. The selected Verdaux name points inside the discarded search-path component. Both the pinned upstream writer and the combined Lean writer kept that string alive and selected the correct raw directory. The earlier Lean binary refused this input. [Independent control](alias.py), [paired observations](results.json)

The two compiled operations were the byte-valued writer from `adbb3b3` and the source-qualified GNU version reader from `f185e09`. In the merged single-path and multiple-path entry points, the parsed source licenses extra scrubbing, and an actual read of the produced bytes corroborates the version references. Unqualified chains keep the established fallback. [Merged entry points](../../../lean/Patchelf/CLI.lean), [multiple path rows](../../../lean/Patchelf/CLI/PathRows.lean), [definition reader](../../../lean/Patchelf/Elf/VersionDefinitions.lean)

| Observation | Result |
| --- | --- |
| New raw-byte filesystem controls | C and Lean agree on 12 cases covering raw directory and library names, missing files, non-directory components, denied access, directory or malformed providers, machine mismatch, FIFOs and the search stopping after finding a library. |
| A 51-byte malformed provider after a missing provider | Upstream C writes an empty path, whereas Lean returns a malformed-header error and produces no output. Upstream's generic error construction can inherit the previous probe's `ENOENT`. |
| Ordinary version definitions | Both writers remove the obsolete marker on short, long and shrink operations and retain it on removal. Native execution returns 42. |
| Live exact or suffix aliases on short replacement | The combined writer retains the old storage and preserves observed version names. C scrubs the marker and changes the names on these fixtures. |
| Malformed Verdaux links, inconsistent runtime counts or owners | Cleanup by the combined writer falls back conservatively. A successful edit on these controls establishes neither general malformed-input parity nor loader acceptance. |

Both C and Lean use the observed file size before reading a bounded header from a candidate library. A FIFO with recorded size zero and a writer offering 52 genuine ELF bytes exposed the old streaming probe. The old UTF-8 implementation consumed the bytes and chose the directory. The corrected implementation and C reject both text and byte-valued FIFO variants. In the control with an earlier matching provider, the FIFO receives no open. The harness bounds its processes. [Filesystem control](filesystem.py), [Lean search](../../../lean/Patchelf/Elf/ShrinkPath.lean), [POSIX probe](../../../lean/ffi/posix.c)

The local suite reported **75 passed, 0 failed and 2 skipped**, up from 73 passed with the same skips on the parent. Both writers reported **64 passed and 9 identical skips** across the 73 distinct scripts in the official combined harness at patchelf `2b4b49d36b62690860414dd127f567be4f1f3208`. The original `verdef-relocate` and local `version-section-references` checks skipped because the linker did not move the version section. The added native fixtures exercise version-string retention separately. The additional upstream `invalid-elf.sh` passed on C and exited 1 on both Lean revisions. Both Lean binaries emitted the same diagnostic about the invalid section-name table index; the upstream script checks its diagnostic text. [Upstream harness](../run-parity.py), [version regression](../../../lean/tests/cases/version-path-cleanup.sh), [local byte search regression](../../../lean/tests/cases/63-cli-shrink-raw-paths.sh)

The integrated CLI was built once with Lean 4.29.1. The compiler inputs in the inherited directory matched production parent `3b5f6f9`. Thirteen affected project modules, the changed C object/library and the executable were rebuilt. Of the 84 compiled module artifacts, the other 71 match the consistent parent by digest. All 1,740 fresh and 2,451 inherited project import artifact paths were checked. Original inherited paths were present and matched the selected artifacts. The separate executable-search proof replay checked 23 original and 29 new declarations for standard axioms. These are finite execution controls and specific search laws. [Source and observation receipts](results.json), [search proofs](search-proofs.json)

## Reproduce

Use a fresh writable directory on an ordinary Linux ELF64 little-endian host, with a C compiler, Python and native glibc. Run the filesystem controls as a non-root user so permission denial is effective. Set `REVIEW` to this directory, `ORACLE` to the pinned upstream C executable, and `CANDIDATE` to the production executable. The generated paths include the private directory's name, so absolute build directories affect ELF hashes.

```sh
python3 "$REVIEW/alias.py" prepare "$PWD/alias"
python3 "$REVIEW/alias.py" run "$PWD/alias/source.so" "$ORACLE" "$PWD/alias/oracle.so"
python3 "$REVIEW/alias.py" run "$PWD/alias/source.so" "$CANDIDATE" "$PWD/alias/candidate.so"

python3 "$REVIEW/filesystem.py" setup "$PWD/providers"
python3 "$REVIEW/filesystem.py" run "$PWD/providers" "$ORACLE" "$PWD/upstream-results"
python3 "$REVIEW/filesystem.py" run "$PWD/providers" "$CANDIDATE" "$PWD/lean-results"
```

For the official suite, use [prepare.sh](../prepare.sh) to build C and the native fixtures together at their final paths, then run [run-parity.py](../run-parity.py) with `--suite combined` successively for each binary. Supply the zsh executable on its `--tool-path`. The separate invalid-input control used the original `tests/invalid-elf.sh` from the pinned source, a 60-second timeout and a 1,500,000 KiB virtual memory limit. Run `lean/tests/run.sh` with `PATCHELF_C_BIN` and `PATCHELF_BIN` set to the exact binaries. The local packed-PHT case additionally used the established coreutils fixture and its x86-64 QEMU runner. [Packed-PHT control](../../../lean/tests/cases/54-cli-set-rpath-relocate-pht.sh)
