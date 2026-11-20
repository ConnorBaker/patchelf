# Independent review of mapped-only MIPS dependency removal

The exact command `--remove-needed libfoo.so --output OUT INPUT` and the source certificate emitted byte-identical files on both qualifying sources. The complete output digests start with `fa6cb4d2` (also-suffix) and `d7aa0f0d` (required). The proof concerns the reached command and its actual file write. Removing a genuinely required dependency can leave a program unable to load. [Operation and fixtures](../qualified-mapped-removal/README.md) · [Hashes and outcomes](receipt.json)

A replay compiled all 19 research sources into one initially empty import directory against production `68a28ee6` on Lean 4.29.1. They contain 1,428 physical lines and 1,330 nonblank lines. The receipt records 75 transitive research artifact bindings. The audit checked every one of the 776 owned declarations for axioms outside the three standard Lean axioms. Kernel replay covered Join and Certify. The inherited production check compared 102 Lean sources with the pinned Git tree and 5,286 setup-selected project artifact paths with the selected build. SDK and external package artifacts are outside that last count. [Source catalogue](selected.json) · [Audit](Audit.lean) · [Product binding](binding.py)

Reopening the emitted also-suffix file and independently removing the requested spelling from the source both produce successful identity commands. The source qualifier declines both. Malformed bytes and missing input leave the pre-existing destinations intact. Using directories as destinations produces IO errors in both runners. The replay checks all seven cases and the immutability of every available input. [Controls](controls.py)

Two assumptions failed during the review. Selecting a file solely by its basename picked an obsolete private PrimaryIdentity draft, which failed to compile. The actual source selected by the joined proof has SHA-256 prefix `eadf2005`. An early comparison also assumed that older hand-computed layout outputs matched the published file. The older also-suffix output differs at file offset 196828. The older required output differs at 196820 through 196822. Both ordinary-command outputs match the certificate exactly. [Per-case differences](receipt.json)

## Replay

Use the pinned, built production worktree, the matching release SDK root and the frozen production executable whose hashes are recorded in the receipt. In the following command, `q` denotes the checked-in qualified-mapped-removal directory. The runner creates a new results directory, rechecks project bindings and recompiles the research code. Supplying the compressed fixtures suffices for the seven cases. The historical layout comparison also runs when the earlier raw fixture outputs are available alongside the inputs.

```sh
./replay.sh "$new_results" "$sdk" "$product_lean" "$binary" "$q/fixtures" \
  "$q/sources" "$q/../source-compaction-rows" \
  "$q/../../foreign-soname/stored-source-law/sources"
```
