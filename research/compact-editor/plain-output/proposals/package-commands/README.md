# Publishing a package with a new dependency

A GNU shared library gained a new, working dependency under `--no-clobber-old-sections --add-needed` without requiring a new policy for every explicit output. The experiment ran the same version of the command with three possible choices for output-file admission. On GNU-produced sources the choices differ even when the original process and its provider both work. [Running dependency test](added.py) · [160 ordinary file actions](file_actions.py) · [Source fingerprints and results](comparison.json.gz)

The source DSO loads `libprior.so.1` through its own RUNPATH and returns 17. The command asked for the old NEEDED listing, a new `libgraft.so.1`, unchanged original section bytes, and a separately named output. Upstream and all three new variants printed only `libprior.so.1`. They retained the source bytes and timestamp, wrote the existing destination with its 0640 mode, preserved the original DYNAMIC and linked string-table bytes, and reported the two names in the requested order on reopening. The second dependency supplied a newly reachable function returning 73. Withdrawing it made the published package fail to load while the source still ran. The previous editor printed the original name and refused the file. The joined Lean outputs were 197,208 bytes; upstream's was 132,489. [Package source and process assertions](added.py) · [Selected ADD writer](../../../shared-path-inventory/no-clobber/flagged-add-needed/seq.patch) · [New maintained assertions](../../../shared-path-inventory/no-clobber/flagged-add-needed/regression.patch)

## Output and stack selection

GNU objcopy removed the section headers from a working private-provider PIE. Its program table and mapped stack remained available. In all successful cases the published or unchanged program still called its private provider and returned 73. Each command ran on its own copy with known timestamps and destination contents. [GNU source builder](../../gnu-packages/fixtures.sh) · [Requests and filesystem assertions](file_actions.py)

| Action on the sectionless program | Upstream | Previous or ADD-only | Admission for every explicit output | Admission for explicit copies, including queries |
| --- | --- | --- | --- | --- |
| Plain explicit copy | Refuses | Copies | Refuses | Refuses |
| Stack print, in place | Refuses | Prints | Prints | Prints |
| Stack print, explicit output | Refuses | Prints and copies | Refuses before stdout | Refuses before stdout |
| Stack SET, in place | Refuses | Edits | Edits | Edits |
| Stack SET, explicit output | Refuses | Edits | Refuses | Edits |
| Stack print and SET, explicit output | Refuses | Prints and copies | Refuses | Refuses |
| Same OS ABI, explicit output | Refuses | Copies | Refuses | Copies |
| Changed OS ABI, explicit output | Refuses | Edits | Refuses | Edits |

Stack print suppresses the stack mutation in the existing command, so the last column treats the combined request as a query. The command-aware alternative still needs an inventory of all mutators to decide what the copy is, and a syntactically requested identity ABI assignment can bypass the directory reader. Applying the directory reader to every explicit output instead removes a working selective setter. Keeping existing copy admission preserves both stack forms and also preserves the upstream plain-copy discrepancy. The earlier quiet-only alternative treats a supported printer differently again. [Alternative classification](copy-with-printers.patch) · [All-explicit proposal](../explicit-output.patch) · [Quiet-only proposal](../quiet-only.patch)

## Tests and cost

All four Lean executables passed 63, failed two and skipped ten on the unmodified upstream Automake suite. All 74 distinct named script verdicts agree (the 75-entry automake list contains `empty-note.sh` twice). C++ passed 65 and skipped ten. Both directory proposals reached additional assertions within the same still-failing input-validation script. The other failure concerned the original shared symbol name. Each run restored the identical generated tests, with all 105 tracked fixture blobs checked before testing. The fixed environment set PATH to `/usr/bin:/bin`, LC_ALL to C, and SEED to 2085591. [All verdicts](comparison.json.gz) · [Ordinary upstream driver recipe](../../../raw-provider/component-split/whole-suite/official.sh)

The all-explicit proposal failed the unchanged maintained stack test. That test simultaneously shows a property of the prior editor and a divergence from upstream. With an unreadable section directory, the previous program-table reader can print or set the stack bit. Upstream refuses both in this fixture. The all-explicit change also refuses SET with an output filename while its in-place setter still runs the edited program with an executable stack. The full maintained suite then passed under a private comparison that checked both source modes and paths. The command-aware variant passed the retained suite unchanged. The selected ADD-only variant passed its augmented maintained suite, including guest execution and the actual Nix reference scanner. [Private stack comparison](stack-comparison.patch) · [Maintained stdout, environments and digests](comparison.json.gz)

| Ordinary implementation | Physical Lean lines | Native bytes | Native SHA-256 prefix |
| --- | ---: | ---: | --- |
| Previous, 6e2c9c9f8 | 3,994 | 8,831,496 | 262628dd |
| Explicit-output proposal + initial ADD | 4,032 | 8,848,224 | acdbf34e |
| Copy-with-printers proposal + initial ADD | 4,038 | 8,848,840 | b68dd5ee |
| ADD-only final reader | 4,000 | 8,835,608 | bd138918 |

Against 6e2c9c9f8's 7,154-line graph, the two intermediate proposals add 38 and 44 lines respectively; each prior 33-name Audit built. The test-only stack comparison is separate. The final ADD-only release used another proof distribution: its ordinary and maintained files from this run all match `17b7f02a6`. The full source comparison found differences in three proof modules, README and suite metadata. That release's fresh proof verification and total must use its own graph. [Original full graph](../../../shared-path-inventory/no-clobber/qualified/shared/nodeflib/first/packed-path/README.md) · [File hashes and source exceptions](comparison.json.gz)

The package scripts take five executable paths in the table order, with upstream first. To rebuild the all-output native, apply [explicit-output.patch](../explicit-output.patch) and [the initial ADD patch](../../../shared-path-inventory/no-clobber/flagged-add-needed/candidate.patch) to a clean archive of `6e2c9c9f8`; add [the classification change](copy-with-printers.patch) for the next variant. The standalone alternative uses [seq.patch](../../../shared-path-inventory/no-clobber/flagged-add-needed/seq.patch) and the [maintained test](../../../shared-path-inventory/no-clobber/flagged-add-needed/regression.patch) on that same base. Build with its pinned Lean 4.36.0-rc2 using `lake build patchelf` inside the editor directory. The reference C++ and Automake inputs are pinned at `2b4b49d36b62690860414dd127f567be4f1f3208`.
