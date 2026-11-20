# Independent review of the ordinary fitting command on d18

The d18 command computes the actual physical write from the original input with `readSlotPlan`. The qualifier resolves the original header and parse, the slot selected by the ordinary writer, its byte patch, cap and enrolled reads. It uses the cap to derive the same bytes as the range used by the existing semantic checker. The parser proof derives successful interpretation of those emitted bytes from original geometry and validation. It returns an equation for the literal ordinary command in both debug settings. The equation includes initial file IO. The successful qualifier establishes neither unconditional filesystem success nor preservation of observations outside the registered contract. [Source-rooted execution](../source/D18FittingPublic.lean) · [Literal equation](../source/D18FittingRun.lean)

The `Public` proposition has the identical written body used in the 9e proof. It applies the selected revision's actual production operations. Source election, validation and admission have changed between revisions. On 9e, `FittingQualifiedRun` returns an accepted typed slot. On d18, `D18FittingRun` returns the selected write, a proof that every enrolled read survives and the requested whole-image raw-string changes. This family uses the regular four-argument setter and an existing RUNPATH. Both debug settings have a proof. The source explicitly fixes `forceRpath = false` and requires `q.row.tag = .runpath`. Running the native d18 command with `--force-rpath` on the same installed Nix produced a different binary with RPATH. [Mode and output controls](native.json)

## Costs and imported evidence

| Actual compiler root | Research modules / physical lines | Production modules / physical lines | External Cli modules / physical lines | Total |
| --- | ---: | ---: | ---: | ---: |
| 9e literal command | 103 / 7,324 | 110 / 33,490 | 2 / 1,778 | 215 / 42,592 |
| d18 literal command | 113 / 7,872 | 110 / 33,579 | 2 / 1,778 | 225 / 43,229 |
| d18 source probe | 114 / 7,888 | 110 / 33,579 | 2 / 1,778 | 226 / 43,245 |

The full literal command adds 637 physical lines. The research cone adds 548 lines and the production cone adds 89. The older `ProducedSource` proof checks the complete original `versionSlot` result a second time. Its isolated d18 research cone costs 726 lines in 10 modules. The selected `SlotPlan` checks the patch and its bound using the actual outcome of the first election. Its corresponding cone costs 390 lines in five modules, with identical production/Cli ancestry for these two isolated roots. The 336-line difference belongs to electors that return different proof records. Other parts of the complete caller still read original properties for the registered effects. No claim about overall running time or a universal equivalence of accepted inputs follows. [Exact differences and costs](costs.json)

The raw `SourceQueries` reader reaches six research modules and 519 lines, plus 23 production modules and 5,749 lines. Four research modules and 273 lines are unique to this import in the full caller; the other modules also serve independent obligations. The earlier draft cost nine fewer lines and proved absence/presence on output alone. [Source and target query obligations](../source/SourceQueries.lean) · [Earlier output-only discriminator](QueryPairs.lean)

The independent audit used compiler `--deps` on all 226 source modules, preserving the distinction between SDK and project dependencies. All 491 direct relationships and 8,010 transitive relationships reconstructed the recorded module identities. Four research artifacts reused from 9e have identical source and artifact ancestry throughout. Ten externally supplied d18 artifacts matched at their original inputs across 16 direct relationships and 40 compiled facets. The producer rebuilt 100 research modules in this closure. The independent verifier recompiled seven targeted modules, including the final proof roots, and compared their artifacts byte for byte. The kernel replayed all 114 research modules, including the test driver, in the same isolated environment. [Counts and recompilation records](audit.json) · [Module identities](identities.json.gz) · [Original external bindings](external-facets.json.gz)

```sh
python3 check.py --imports "$VERIFIED_IMPORTS" --sdk "$SDK"
```

The parent packet provides source reconstruction and the bounded rebuild. This command checks the independently derived module identities against the published source graph and can repeat the kernel check for the seven rebuilt modules. [Parent replay](../verification/README.md)

## Which reference change is proved?

The old output-only query result admitted an empty registration list, an invalid four-byte obsolete key, an already-absent 32-byte key, and the genuinely removed provider hash on the installed Nix executable. Every successful case selected the same normal output. A width-32 view cannot contain a four-byte key. Absence of that malformed key on output said nothing about removal. The final qualifier requires an actual 32-byte source occurrence for each registered obsolete key and proves it absent on output. The empty list still registers no raw obligations. [Frozen output-only fixture test](PriorQueryControls.lean) · [Final source probe](InspectDirect.lean) · [Results](controls.json)

| Same source and request | Earlier output-only query | Final public command qualifier |
| --- | --- | --- |
| No registered pair | Admits | Admits |
| Four-byte obsolete key, retained live hash | Admits | Refuses |
| Already-absent all-zero ASCII hash, retained live hash | Admits | Refuses |
| Originally present obsolete provider hash, live hash inside new spelling | Admits | Admits |
| Same obsolete hash, live hash retained elsewhere outside the slot | Refuses | Refuses |

The last row separates truth from this source qualifier's domain. The obsolete hash occurs once before and zero times after; the other live hash occurs twice on both sides. The public qualifier requires an occurrence of the live key inside the slot's planned bytes. The raw registered query itself counts exact 32-byte substrings anywhere in the file. A set of raw pairs is a separately requested observation. A successful empty registration does not imply removal of every Nix reference.

The final independent executable admitted both installed files with genuine obsolete/live pairs. The entire computed outputs matched the actual d18 ordinary executable. Their lengths were 8,288,104 and 10,939,616 bytes. The driver distinguishes explicit refusal text from a successful admission even though both diagnostic branches return normal IO status. [Independent control data](controls.json)

A single nonzero byte at file offset 852 distinguishes the 9e and d18 source families. The 9e literal qualifier refused this file with `unsupported slot geometry`. The d18 qualifier admitted the same file, preserved byte 165 at that offset and matched the full normal output hash `43609232…`. An initial independent batch mistakenly assigned this modified file the pristine expected output. That redundant invocation was stopped. The verified result compares the modified source to its own actual normal output. This establishes one source-domain difference; no general historical domain inclusion was proved. [Matched source and output receipts](controls.json)
