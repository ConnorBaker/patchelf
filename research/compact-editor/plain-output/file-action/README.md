# Plain output through the public byte-argv entry

For a qualified original ELF, the ordinary `--output DEST INPUT` command calls the actual file writer with DEST and the entire input byte array, including bytes beyond the ELF extents. The writer runs in the world returned by the input read. Its IO result determines the exit code and any write-error diagnostic. A zero-section source that passes the initial header and program-table bound reaches the sectionless diagnostic in that same post-read world. The failure equation only performs the actual stderr action and returns 1 on its success. It also retains the error and final world of a failing stderr. Both theorems use `mainBytes` and require no successful destination write or successful diagnostic. [Public IO equations](PlainFile.lean) · [Ordinary writer continuation](../../../../editor/proofs/OneInput.lean)

`PlainOutput.fromSource` takes the original format and directory reads. Both declared tables fit the source, the section count is positive, and both strides match the ELF class. The selected section-name table lies inside the input and has a positive, NUL-terminated byte extent. The source name indices of positive section ordinals fall inside that extent. `PlainOutput.emptySections` only requires the accepted header, a bounded program table and a section descriptor with count zero. In either theorem the arguments are UTF-8 encodings of strings, the source filename does not start with a dash, and the nonempty literal destination does not start with an at sign. The environment lookup returns no debug setting and the actual file read succeeds. These premises identify the ordinary non-debug single-file call. [Source admission](../admission/CopySource.lean) · [Refusal priority](../admission/Refusal.lean)

The identical 120-line proof checks on the quiet-only candidate `e9f41132` and the explicit-output candidate `7965235c`. The two callers differ on commands combining output with print or edit options. The GNU package comparisons exercise that boundary. [Candidate sources and build bindings](../proposals/builds.json) · [Package observations](../gnu-packages/README.md)

## Existing proof graph

The historical FirstPath proof projected every command's edit into an in-place change. Its two callers both construct commands with an absent output path. Giving this local lemma their actual condition recovers both proofs and preserves every exported signature. It replaces four source lines with four, with no additional executable code. The original proof sources failed at that projection on the quiet-only candidate. All registered modules then built on each candidate. The 33 public root types have the same 844,561-byte representation and SHA-256 on the baseline and both candidates. The registered axiom checks and the fresh kernel checks passed. [Local proof change](proof.patch) · [All 33 signature comparisons](Signatures.lean) · [Hashes and checks](receipt.json)

| Physical Lean lines | Baseline | Quiet-only | Explicit output |
| --- | ---: | ---: | ---: |
| Ordinary executable source closure | 3,993 | 4,033 | 4,024 |
| Product proof modules | 680 | 680 | 680 |
| Existing registered proof clients | 2,480 | 2,480 | 2,480 |
| Existing graph total | 7,153 | 7,193 | 7,184 |
| With both public copy laws and their source proofs | — | 7,352 | 7,343 |

Both added laws together use 159 physical lines, comprising 120 in this client, 30 for original admission and nine for the zero-section implication. The native/build adapter adds 101 C++ and 18 Lake lines on all three. The baseline release also counts 119 proof-package lines, six product-pin lines, a 94-line verifier and its 26-line receipt. The 32-line all-signatures comparison and this research packet are separate audit costs. [Matched baseline measurements](../../resolution-note/repeat/direct-mapped-package.json) · [Candidate source and adapter counts](receipt.json)

## Replay

From the `73d4b4ee6e78c020fb00b45cc14eada2b42e5111` proof distribution, apply either full candidate patch. Each full patch includes the FirstPath change. Build the ordinary package and its registered proofs with Lean 4.36.0-rc2. Place the two source proof files and PlainFile.lean in a private directory listed first on LEAN_PATH, ahead of the registered proof, product and pinned Batteries libraries. Compile them there in this order.

```sh
lean -o CopySource.olean CopySource.lean
lean -o Refusal.olean Refusal.lean
lean -DmaxHeartbeats=1500000 -o PlainFile.olean PlainFile.lean
leanchecker --fresh PlainFile
leanchecker --fresh Audit
lean Signatures.lean
```

The recorded narrow run checked both imports through a single fresh kernel root. The explicit-output run checked the two roots separately. [Candidate patches](../proposals/builds.json) · [Source and facet hashes](receipt.json)
