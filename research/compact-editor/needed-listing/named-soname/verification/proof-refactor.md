# Official suite after simplifying the fitting pathname proof

A clean AArch64 Linux build of `7088f4f21b3d8bd15f540ae855eb7881fc45392e` produced SHA-256 `191d75646afe37180905e5d307a669239c091969dfe9ebf450fd9cff87e4c338`. A separate clean build of the preceding registered revision `1ae46bcf2` produced the same executable. The three fitting proof files went from 426 lines to 409. The Lake library declaration also changed between these releases. It now covers every `Editor` submodule and the `Main` module. [Archived file hashes and measured line counts](proof-refactor.json.gz) · [Library declaration](../../../../../editor/lakefile.lean)

| Automake at seed 2085591 | Passed | Failed | Skipped |
|---|---:|---:|---:|
| Configured upstream C++ `2b4b49d36` | 65 | 0 | 10 |
| Previous Lean `1ae46bcf2` | 63 | 2 | 10 |
| Selected Lean `7088f4f21` | 63 | 2 | 10 |

Each executable ran all 75 entries on fresh restores of the same original fixtures. Automake counts `empty-note.sh` twice, giving 74 distinct scripts. The Lean failures remain the first invalid section-name string-table diagnostic and the four stored copies of the symbol name where `shared-rpath.sh` expects three. The receipt includes every distinct verdict and the logs for all failures and skips. [Current release ledger](../../../../../editor/tests/upstream-suite.json) · [Suite evidence](proof-refactor.json.gz)

The earlier packages and matched-operation runs remain attributed to the source on which they were executed. The previous dependency-trace and kernel checks also retain their own revision. [Installed packages and matched cases](README.md) · [Registered Main dependency](main-root.md)
