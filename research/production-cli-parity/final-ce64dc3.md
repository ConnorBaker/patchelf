# Final package CLI comparison at ce64dc3

The executable was built from `ce64dc3b741ade614bc5037676c8dd1ff705bb61`.
The reference was upstream `2b4b49d36b62690860414dd127f567be4f1f3208`.
Both ran on the same AArch64 Linux host. The machine-readable record binds
the executable, source, test scripts, original fixtures, tool digests, per-test
results, captured logs and the preceding comparison. [Result record](final-ce64dc3.json)

## Results

| Executable | Official scripts, pass/fail/skip | Seeded property, pass/fail/skip | Repeated SONAME updates |
| --- | --- | --- | --- |
| Upstream C++ 2b4b49d | 64 / 0 / 9 | 25 / 0 / 6 in 31 attempts | 2 → 4 LOAD segments |
| Prior Lean 12934ae | 62 / 2 / 9 | 24 / 1 / 3 in 28 attempts | Refused an intermediate edit |
| Selected Lean ce64dc3 | 64 / 0 / 9 | 25 / 0 / 6 in 31 attempts | 2 → 3 LOAD segments |

Every official script had the same exit status on ce64dc3 and C++. Six generated candidates skipped *inside* the property script because a baseline build or run was unavailable. Those six belong to the property's 31 attempts. The nine host-level skips are individual official test scripts. [Seeded property script](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/property-rewrite.sh)

The two prior failures involved composed edits. The earlier writer rejected a file range for section 4 during repeated SONAME changes and a range for section 6 during an add-RPATH/replace-NEEDED sequence in seeded case 3. The selected writer completed the 100 repeated-update iterations, each including native execution, and passed all admitted property cases. Different sufficient LOAD placements realize the same tested outcomes. The local double-growth control adds a NEEDED entry when the string pool and DYNAMIC each exhaust a different LOAD; the patched shared library returns 17 from `use()`. [Upstream SONAME control](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/repeated-updates.sh), [two-table regression](../../lean/tests/cases/61-cli-pool-load-tail.sh)

The local suite ran 75 scripts with 74 passes and one skip. Its conditional version-definition relocation case skipped because the linker's output kept the original definition address. Tests exercised 42 cache construction and edit controls, 11 legacy invalidation controls, four index-related cache-removal controls, and trailing application data across mixed C and Lean edits. The long cache-edit script passed on every cut. Adjacent log completion timestamps on this host were 0.826 seconds for C, 6.094 seconds for 12934ae and 105.846 seconds for ce64dc3. The final run shared the host with a separate suite, so those timings establish an operational cost to investigate and do not isolate its cause. [Cache regressions](../../lean/tests/cases/59-cli-resolution-cache.sh), [trailer regression](../../lean/tests/cases/60-cli-mixed-trailer.sh), [conditional version test](../../lean/tests/cases/version-section-references.sh)

## Source and executable

The parent `0344a3feb650f3c5cc3cdae9417f0e2fbef6ebad` built both Lake
targets from an empty project and dependency build directory with Lean
4.29.1 (`f72c35b3f637c8c6571d353742168ab66cc22c00`) and the declared
lean4-cli revision `7802da01beb530bf051ab657443f9cd9bc3e1a29`. The final
source changed one Lean module and one regression script. We extracted the
final Git tree into a separate directory, copied the consistent parent build,
removed every generated artifact for all nine affected project modules and
the executable, then rebuilt both targets. The build log records all nine
modules. Both builds produced zero warning and error lines. The selected
binary SHA-256 is `025b242ae50cf413cc510885188f7ea2c6bd814891b72fd4708bb7d2a2b91b57`.

## Replaying the two suites

Set `REPO` to a Git repository containing both revisions, `SRC` to a fresh
extraction of the selected tree, and `FIXTURES` to a private upstream build.
Set `OUT` to a new directory name. The fixture preparation builds the
pinned reference and the native package test inputs. Supply the hash-matched
tool directory on `TOOL_PATH`, including zsh. Some official scripts derive
their requested RPATH from the absolute working directory. This comparison
reused the **same** fixture directory for C, the preceding Lean cut and the
final executable. Its 63 original top-level fixture digests match before
and after the run. A different path can change the requested bytes and
layout pressure. [Fixture preparation](prepare.sh), [official suite driver](run-parity.py)

```sh
git -C "$REPO" archive ce64dc3b741ade614bc5037676c8dd1ff705bb61 lean tests research/production-cli-parity version | tar -x -C "$SRC"
(cd "$SRC/lean" && lake build Patchelf patchelf)
BIN="$SRC/lean/.lake/build/bin/patchelf"
python3 "$SRC/research/production-cli-parity/run-parity.py" \
  --repo "$REPO" --src "$FIXTURES/up" --build "$FIXTURES/build" \
  --exe "$BIN" --output "$OUT" --tool-path "$TOOL_PATH" --suite combined
```

For the local suite set `REF` to the C executable, `HELLO` to the native
fixture, `COREUTILS_LS` to the packed-PHT x86-64 coreutils 9.11 executable
and `QEMU_X86_64` to the Linux user-mode runner. The source fixture, guest
executable and emulator digests are recorded. The hello fixture can be
regenerated using the repository’s build script. Both original and modified
coreutils must execute successfully. Supplying all three reference variables
also runs the optional source-pinned compiler endian and GNU string-consumer
comparisons. [Local runner](../../lean/tests/run.sh), [hello fixture](../../lean/tests/fixtures/build.sh)

```sh
PATCHELF_BIN="$BIN" PATCHELF_REFERENCE="$REF" PATCHELF_C_BIN="$REF" \
PATCHELF_UPSTREAM_2B4B49D="$REF" PATCHELF_TEST_HELLO="$HELLO" \
PATCHELF_TEST_LS="$COREUTILS_LS" PATCHELF_TEST_LS_RUNNER="$QEMU_X86_64" \
LC_ALL=C sh "$SRC/lean/tests/run.sh"
```
