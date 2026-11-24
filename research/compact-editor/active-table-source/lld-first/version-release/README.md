# Ordinary package coverage of the section-wide version reader

The version reader follows each counted auxiliary chain within the declared ELF section. It sorts the headers and auxiliary records by their file position to check that the occupied intervals are disjoint. LLD can place two Verneed headers before either auxiliary list. On that layout the selected reader refuses an existing-RUNPATH edit. The candidate admits it and the relocated executable calls the requested versioned provider. Installing a *first* RUNPATH on the same versioned executable still reaches a separate DYNAMIC placement refusal. [Reader change](../version-count/disjoint.patch) · [Moved-prefix and installed zlib observations](../package/README.md)

All three executables passed the same 48 ordinary packaging scripts when zsh 5.9 and its zpty module were available. Each passed 47 and skipped zsh completion on the fixed PATH. This corresponds to 48 distinct scripts and 288 recorded script outcomes. The upstream LLD-specific version-definition script belongs to a separate profile. The selected release ledger retains its existing denominator. [Script inventory](../../../raw-provider/nix-fixup/multiple/release-matrix/extent-fd0e939c8/ordinary-scripts.txt) · [Individual results and binary fingerprints](ordinary.json.gz) · [LLD-specific upstream script](../../version-package/README.md)

| AArch64 executable | Fixed PATH | With zsh and zpty |
| --- | --- | --- |
| Candidate Lean, SHA-256 `89dc803f…` | 47 PASS, 1 SKIP | 48 PASS |
| Selected Lean, `291f10ad…` | 47 PASS, 1 SKIP | 48 PASS |
| Upstream C++, `11953edb…` from `2b4b49d3…` | 47 PASS, 1 SKIP | 48 PASS |

The harness configured and compiled upstream and built the tests' fixture targets once. Each run started from the same 191-entry archive and verified the content and executable bits of all 105 upstream Git entries under `tests/`. Of the 191 manifest entries, 137 matched the earlier release's archive exactly. All 288 raw Automake verdict files matched the corresponding historical verdict file byte for byte. Across the ordinary script logs four lines per executable and profile began with literal `patchelf:`, one from `args-from-file.sh` and three cache diagnostics. These sampled diagnostics matched by script in all six runs. Other log bytes can depend on temporary paths, tracing and execution order. These comparisons give no all-input guarantee about the exception a malformed version record produces. [Fixture manifest](fixtures.json.gz) · [Full script logs, verdict files and make output](logs.json.gz) · [Original comparison](../../../raw-provider/nix-fixup/multiple/release-matrix/view-dcf73c108/stock.json.gz)

| Maintained physical lines | Selected | Candidate |
| --- | ---: | ---: |
| Ordinary Lean, complete Main import closure | 4,179 | 4,183 |
| Lean with registered proofs and clients | 7,302 | 7,306 |
| Editor and direct proof package | 7,565 | 7,569 |

The direct package adds 120 C++ lines, 18 Lake lines and 125 lines in the proof registry, proof check command, proof Lake file and manifest. The import walk applies only the reader patch to the frozen source tree. It counts 7,381 lines under the candidate's Audit root, of which 75 belong to the registry already charged in proof-package support. Research, package test harnesses and release authentication are outside this comparison. Adding four lines purchases the measured source admission. The inherited proof count supplies no new proof of that admission. [Count from the frozen tree](ordinary.py) · [Selected cost and proof distribution](../../../resolution-note/repeat/direct-named-path.json)

## Rebuild and replay

Run in the research checkout on GNU/Linux AArch64 with Lean v4.36.0-rc2 on PATH. The ordinary replay expects the selected native at `editor/.lake/build/bin/patchelf` and the upstream commit in the local Git object database. It uses the upstream autotools, C and C++ toolchain, Python 3, GNU make, curl, dpkg-deb and the system AArch64 libtinfo.so.6. It downloads digest-checked Ubuntu sources for zsh and development files for ncurses. The ncurses development package's linker name requires the runtime libtinfo soname in the extracted link directory. The driver supplies that link and confirms the built shell can load zpty. [Exact preparation and verification](ordinary.py) · [Automake launcher](../../../raw-provider/nix-fixup/multiple/release-matrix/extent-fd0e939c8/ordinary.py)

```sh
set -eu
repo=$(git rev-parse --show-toplevel)
area="$repo/research/compact-editor/active-table-source/lld-first"
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
git -C "$repo" archive 392703b1941fe471ac03553830d08214620cf00a editor > "$stage/editor.tar"
tar xf "$stage/editor.tar" -C "$stage"
(cd "$stage" && git apply "$area/version-count/disjoint.patch")
(cd "$stage/editor" && lake build patchelf)
candidate="$stage/editor/.lake/build/bin/patchelf"
sha256sum "$candidate"
results=$(mktemp -d "$PWD/ordinary-results.XXXXXXXX")
python3 -B "$area/version-release/ordinary.py" "$candidate" "$results"
```

The checked candidate SHA-256 is `89dc803f9bfdcdf737b3ab227461a6f0719ac4671f384e745b6234ab91be90d5`. The replay records binary digests for the local C++ and shell builds, whose paths can enter their artifacts. The runner checks both Lean binary digests before invoking Automake.

A second build from a new temporary directory reran all six suites with the published command. The 288 verdict files and the sampled diagnostic lines matched the archived run. Its C++ executable, shell executable and 54 generated fixture digests differed. Python's tar extraction also cleared group write on 105 tracked source files. All 105 passed the driver's Git blob and executable-bit checks. The zpty module had the same digest in both runs. The compressed raw logs above come from the first run. [Independent rebuild fingerprints and comparison](replay.json.gz)

## Sharing a version-definition auxiliary record

Two parents can reach the very same Verdaux record and obtain the same parent name and successor. The disjoint reader rejects the corresponding edits on the GNU version-inheritance fixture. The typed reader permits that precise sharing for definition auxiliaries and keeps the bound on the number of visited rows. A partially overlapping pair still fails. This costs two additional lines in the full editor. [Reader](../version-count/shared-aux.patch) · [Version inheritance and partial overlap](../version-count/parents.json)

To build this variant, extract the same frozen editor into another empty directory and apply `shared-aux.patch` in place of `disjoint.patch`. The same `lake build patchelf` produces the typed native. Pass the disjoint native as the comparison when replaying both ordinary profiles.

```sh
python3 -B "$area/version-release/ordinary.py" "$typed_native" "$typed_results" --previous "$candidate"
```

On the same 191 fixture entries, with the same shell, zpty module and upstream executable as the first run, the typed native (`0387d0b5…`), disjoint native and upstream each passed 47 with one fixed-PATH skip and passed all 48 with zsh. All 288 Automake verdict files matched the historical verdict files, and the same four sampled diagnostic lines matched by script in each run. The typed source measures 4,185 ordinary lines, 7,308 with registered proofs and 7,571 with the complete direct proof package. [Typed results, source costs and binary fingerprints](typed/ordinary.json.gz) · [Typed run logs](typed/logs.json.gz) · [Typed fixture manifest](typed/fixtures.json.gz)
