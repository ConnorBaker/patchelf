# Shared ELF reader on the upstream packaging scripts

The integrated editor, preceding Lean editor and configured upstream master agreed on all **330 actual script/profile observations**. Every individual Automake verdict file also matched the corresponding file in the preceding campaign byte for byte. No script in the measured set failed. This matrix tests general packaging compatibility. It gives no separate evidence for a first-versus-last repeated RPATH because the selection was kept fixed. [Raw logs and verdicts](script-logs.json.gz) · [Previous selection](../assignment-e19d4a52d/stock.json.gz)

| Scripts actually run per executable | Pass | Skip |
|---|---:|---:|
| Fixed PATH, ordinary packaging | 47 | 1 |
| Fixed PATH, placement and linkers | 5 | 2 |
| Fixed PATH, additional packaging | 5 | 0 |
| Fixed PATH, two interpreter-note edits | 2 | 0 |
| Real zsh, ordinary packaging | 48 | 0 |

The fixed groups cover 62 distinct names. Automake lists one passing note script twice. Counting list entries gives 60 passes, three skips and 12 unverified entries in its inventory of 75. The 48-script real-zsh profile is additional. The property-rewrite script completed 25 successful cases, with zero failures and eight skipped attempts at seed 2085591. [Profile and script results](stock.json.gz)

The candidate was built from `dcf73c108dd5898487b04e2fc040123352aae904`, executable SHA-256 `291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa`. Rebuilding `e19d4a52d6578db1f74769b39f1a588e74f22c8a` reproduced the measured preceding `37f2143c…` executable. All 100 tracked editor files in each archive matched the Git blobs and executable-mode bits. The configured C++ executable was built from `2b4b49d36b62690860414dd127f567be4f1f3208` and had SHA-256 `b88cc810ee943e78c8032a508d91742d02480dbf24841237bc6c6150227d5d66`. [Source manifests](editor-files.json.gz) · [Executable hashes](stock.json.gz)

The three commands used one restored fixture archive, with 105 tracked upstream inputs verified before each profile run. Of 191 fixture records, 137 also matched the previous campaign. The zsh source, its ncurses development package and the loaded zsh/zpty module matched the previous digests. The stock receipt’s SHA-256 is `0b30922ce720bc742afd91f4c03cc8f03707aadab6f9e33bb13e7e15a35dd2e5`. The raw logs’ SHA-256 is `e0e5a201a39857ec3a2ae2f90be6df5b47d5f2729f0476b779ac4143f7790dc3`. [Fixture manifest](fixtures.json.gz) · [Evidence checks](verify.py)

To replay, use the [previous fixture preparation](../assignment-e19d4a52d/README.md) and [existing allowlisted runner](../assignment-e19d4a52d/profiles.py). Archive the above candidate and previous editor as `product/editor` and `earlier/editor` under the private stage, build each with its pinned Lake SDK and copy their normal binaries as `candidate` and `selected`. Supply the same configured master at `reference`. After the runner completes, `python3 -B verify.py STAGE OUTPUT_DIRECTORY` verifies every reported script result, compares its individual raw verdict file, and seals the evidence. File digests involving temporary paths can vary across clean constructions.
