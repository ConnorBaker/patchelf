# Selected upstream script results

The complete fixed-PATH run compared the Lean SHRINK release `10bfd8e4e`, its predecessor `4533b4dbc` and C++ `2b4b49d36` on the same upstream fixtures. Lean SHA-256 `9b821eb7745a95e4d90eab96832c42ed20ed2a608b0fd9dbe5dbd0c3266a880f` reproduced every predecessor verdict. The earlier technical profile with 63 observed names is preserved below. [Release packet](shrink-suite.json.gz) · [Previous complete fixed run](complete-receipt.json.gz)

| Profile | Distinct scripts | Both Lean binaries | C++ |
| --- | ---: | --- | --- |
| Full fixed PATH | 74 | 63 pass, 1 fail, 10 skip | 64 pass, 10 skip |
| Ordinary with zsh and zpty | 48 | 48 pass | 48 pass |
| Version definitions with LLD 22 | 1 | 1 fail | 1 pass |

`invalid-elf.sh` distinguishes Lean and C++ in the full fixed run. With LLD available the Lean releases both refuse the first RUNPATH edit in `verdef-relocate.sh`. Counting `empty-note.sh` twice, as the upstream list does, adds one pass to each 75-entry total. The host profile provides 25 successful property cases in 33 attempts at seed 2085591. The maintained harness also ran with four QEMU guest targets and the Nix scanner. The 251 recorded package-test subprocesses agree between the two Lean binaries. [Fixed Automake logs](shrink-fixed.json.gz) · [zsh and LLD results](shrink-profiles.json.gz) · [Maintained package and guest runs](shrink-maintained.json.gz)

From the repository root, run `python3 -B research/compact-editor/resolution-note/repeat/replay.py --status` to check the current plan and receipts. The fixed-profile reproducer accepts the original selected native, an output filename, and a candidate source/native pair. The verifier checks each actual script outcome and test membership against the pinned upstream tree. [Fixed replay](full-fixed.py) · [Verifier](verify.py) · [Current ledger](../../../../../editor/tests/upstream-suite.json)

## Historical partial profiles on the version-occurrence release

The executable in these historical profiles comes from `4533b4dbccd45caad9a0160486193bf38e8fc1ff` and has SHA-256 `d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff`. The two upstream builds use master `2b4b49d36b62690860414dd127f567be4f1f3208`. The ordinary and supplemental reports identify their own reference executables and fixtures. [Combined receipt](receipt.json.gz) · [Ordinary source and replay](../occurrence-review/README.md) · [Supplemental source and replay](../occurrence-suite-extra/README.md)

| Profile | Actual scripts | Selected Lean | Upstream |
|---|---:|---|---|
| Ordinary, fixed PATH | 48 | 47 PASS, 1 SKIP | 47 PASS, 1 SKIP |
| Supplemental, fixed PATH | 15 | 12 PASS, 3 SKIP | 12 PASS, 3 SKIP |
| Ordinary with zsh and zpty | 48 | 48 PASS | 48 PASS |
| Version definition with LLD 22 | 1 | FAIL | PASS |

The two fixed profiles cover 63 distinct scripts, with 59 passes, four skips, and 11 further names unverified. Upstream lists `empty-note.sh` twice, yielding 60 passes across the 75-entry list. On fixed PATH the available linkers leave the version-definition section in place, so the script skips. With LLD the C++ editor moves it and retains the versioned export. The selected Lean editor refuses the requested edit. The fixed-PATH property script separately reports 25 passes and eight cases skipped before editing in 33 attempts at seed 2085591. [Raw fixed and zsh logs](../occurrence-review/ordinary/logs.json.gz) · [Supplemental logs](../occurrence-suite-extra/logs.json.gz) · [LLD package observations](../occurrence-suite-extra/receipt.json.gz)

Four maintained package groups ran 251 subprocesses against the current test tree. The historical 238-call comparison uses the earlier fixture tree. [Maintained receipts](../occurrence-suite-extra/maintained.json.gz) · [Actual subprocesses](../occurrence-suite-extra/maintained-calls.json.gz)

From the repository root, `python3 -B research/compact-editor/resolution-note/repeat/replay.py --status` checks the assembled ledger, reports and selected proof release. The ledger verifier reads each actual Automake TRS and script log, checks its native and compressed input digests, reconstructs the originally tested patch from the two Git revisions, and derives the counts from upstream's `TESTS` variables. During verification, substituting an incorrect supplemental digest, selected native, version source digest, fixed verdict or LLD verdict was rejected independently. The previous release ledger is archived as Git object `ad54bbbe1c35be9867a3e589302e2c02afc3aff7:editor/tests/upstream-suite.json`. [Verifier](verify.py) · [Selected ledger](../../../../../editor/tests/upstream-suite.json)
