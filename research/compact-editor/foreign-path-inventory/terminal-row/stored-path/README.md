# RUNPATH insertion using an original string

The Lean theorem establishes success of the pure setter `Dynamic.insertPath` for **each of the 83 distinct nonempty string-table suffixes** in this GNU AArch64 library, at **every** optional page-size argument. The output is exactly the original file with one RUNPATH cell installed at the original terminator and the original terminator copied into the next cell. The production role and operand readers reopen that file and satisfy the terminal insertion relation. The package-specific proof uses native evaluation. The kernel-only result on arbitrary files reaches the byte construction and identifies the only possible public winner. Public success over the entire reusable profile remains open. [Finite theorem](Finite.lean) · [Generic source proof](Stored.lean) · [Terminal numeric theorem](../Terminal.lean)

## Results on arbitrary source files

* `residentPage` proves equality of the **entire result** of `Dynamic.insertPath` at the supplied page size and at `none`. The original image must have both path tags absent, an absent cache marker and a NUL-free spelling elected by the actual pool scan. A suffix qualifies. The proof follows incumbent and stored-index priority and derives identity of the chosen pool. [Page.lean](Page.lean)
* `Original.bodies` derives the ordinary head constructor's refusal and the terminal constructor's success, including its fresh numeric reread and original stop check. The source supplies two complete cells, a stopped sequence, directory and section-name separation, and the original permissions for both placements. The head permission fails on the subscribed library because a shift changes a named object's byte. The terminal permission succeeds. The generic section framing result holds under every list of page sizes. [Stored.lean](Stored.lean) · [Original qualifications](Qualify.lean)
* `Original.winner` reaches the actual public setter and proves that any returned success is this exact file, with the full terminal `Prepended` relation. The remaining generic implication is acceptance of the final independent readers. The actual command re-elects its image, compares the named DYNAMIC objects, traverses symbol/hash/relocation/version inputs, and compares its role/name sequence and retained ordered operands. Assuming their desired target equalities would assume the acceptance under investigation. [Production readers and constructor](../../../../../editor/Editor/Dynamic.lean) · [Pinned implementation and interfaces](../replay.py)

## Package-specific theorem and controls

The sole hypothesis of `allStored` is membership in an original-file list of first-NUL spellings. The finite check obtains the source-elected index, computes the expected bytes from the original terminal, runs the actual checked head and terminal constructors once per spelling, and extracts the proof the chosen branch carries. The generic page theorem lifts those concrete successes to arbitrary page settings. The generated original is 69,280 bytes with SHA-256 `bf5dddd33c43460dfbf0b33de30aa1121a15f42049084980d6c5cb91c7ff21e0`. [Source and subscriber construction](../packages.py) · [Finite check](Finite.lean)

| Control | Observed outcome |
|---|---|
| All 83 ordinary SET requests, each with and without `--print-rpath`, using `--output` | Bare stdout is empty. With print it is the original empty line. Each pair emits identical bytes. Fresh RUNPATH and SONAME read the requested suffix and `/foo`. The independent ELF parse confirms the same pool, all 20 retained dynamic rows, the expected added index and the original stop. |
| All 83 published bare-SET files, opened in separate native processes | `flag_byte` reads 14 through its DYNAMIC binding, and `package_value()` returns 37. |
| Same spelling `/foo`; restore the named object's GNU-linked data location | Index 109 is still elected and both candidate permissions now succeed. The public setter selects the head and its result differs from the proposed terminal bytes. |
| Same subscribed original; request `/not-stored` | The CLI succeeds with the requested final pathname. This placement falls outside the original-resident hypothesis. |

The pure theorem ends at `Dynamic.insertPath`. The normal CLI must still parse nonempty SET, check the header, read `pathNames?` as a present image with both path tags absent, and enter the empty-current-path branch. The original absence of the cache marker must reduce `ResolutionCache.edit` to the same file action. A file-level theorem would also account for the optional original print, successful `readInput`, successful `writeOutput` at the chosen destination, and exit status. All 166 ordinary commands used `--output`; the test exercises those effects separately. No in-place IO theorem follows from `allStored`. [Command entry](../../../../../editor/Main.lean) · [Cache dispatch](../../../../../editor/Editor/ResolutionCache.lean) · [Package checks](cli.py)

The three generic lemmas audited use `propext`, `Classical.choice`, and `Quot.sound`. The finite theorem adds one generated `native_decide` axiom. Fresh kernel checking verifies the surrounding argument and retains that dependency. Replacing `native_decide` by `decide +kernel` hit Lean's 1,000 MiB cap for all suffixes and for `/foo` alone. [Reproducer](replay.py)

## Matched cost

The 4,027-line maintained base and the 132-line prior numeric proof total 4,159. The generic extension costs 28 in `Page.lean` and 134 in `Stored.lean`, for **4,321**. The finite certificate alone imports the numeric module, the 28-line page argument and 47 lines of finite proof, for 4,234 plus the generated 162-line fixture literal. Both proofs together cost **4,368**, or **4,530** with the generated literal. No production code retires. For a different library the finite theorem requires a new input binding and evaluation. The 22-line qualifier, 40-line CLI controls and 87-line replay are separate verification support. [Prior complete accounting](../README.md) · [Whole-command comparison](../../terminal-policy/README.md)

With Lean 4.36.0-rc2 on PATH and the matching AArch64 GNU compiler/linker, run:

```sh
python3 replay.py --library /path/to/frozen/.lake/build/lib/lean --native /path/to/patchelf --kernel --kernel-control
```

Omitting `--library` reconstructs the pinned editor. The verifier authenticates its compiled modules before elaborating the research files. Native comparisons use the selected 51556601 binary.
