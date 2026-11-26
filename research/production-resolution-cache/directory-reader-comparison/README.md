# Does one validated ELF table reader simplify the note and dependency realizations?

A valid table descriptor denotes a function from a byte buffer to decoded rows. The note reader fetches first and applies that function to a clipped buffer. The linked reader can acquire the function first and applies it to the supplied buffer. Both already interpret every field through the same ELF directory schema. The comparison proves equality of each complete acquisition query to the existing caller on every input. This includes errors, fetch order and continuations for arbitrary returned buffers. The three executable controls distinguish a table inside the header, an incorrect stride and an ordinary table. [Equality proofs and controls](DirectoryReaderComparison.lean) · [Original field schema](../../../editor/Editor/Header.lean) · [Note reader](../../../editor/Editor/ResolutionView.lean) · [Linked reader](../../../theory/ElfTheory/LinkedOwners.lean)

| Frozen project sources | Original | Proof-only change | Shared decoder |
| --- | ---: | ---: | ---: |
| Seven affected files | 1,303 lines / 69,644 bytes | 1,298 / 69,449 | 1,298 / 69,539 |
| Production command, 41 modules | 5,423 / 284,913 | 5,423 / 284,913 | 5,427 / 285,174 |
| Dedicated source command, 57 modules | 7,369 / 390,461 | 7,364 / 390,266 | 7,364 / 390,356 |
| Union, 58 modules | 7,506 / 397,800 | 7,501 / 397,605 | 7,501 / 397,695 |

The frozen working snapshot includes the concurrent split of DedicatedResources and DedicatedRealization and precedes the elected-retirement option. Counts sum complete project Lean files, following imports from ReplacementCmd and DedicatedPath. They exclude the SDK, Batteries, test programs and this experiment. The affected files are Header, ResolutionView, LinkedOwners, DedicatedDirectory, DedicatedPathRoots, DedicatedReads and DedicatedResources. The shared variant also obtains the source rows through the already parsed table specification. Its package replay did not measure execution time. The proof-only control changes the proofs of two existing theorems and removes a local reconstruction of the table parser using Lean's byte-array extraction law. The research constructor incorporates the proof-only control. Its two pre-change files match commit `e2462f817`. [Checked patch](proof-only.patch)

The comparison native (`a57e7a23b3fc575f563fea16f673ba133d675cc3a5bba12d767feeeca5f4f3c3`) linked the ordinary command with the three new production objects. On all six zlib 1.3.2 inputs the selected command (`3aff5d75a1a71bcf680843dec093d88cb6cce6ef61d4ee223604edad13dd3e12`) and the comparison emitted byte-identical SET outputs on the same erased files and printed the same path and dependency. The package replay exercised five dedicated successes and one shared foreign carrier, which used the existing fallback. The directly invoked command still refused setting paths on the six original cached files. The comparison preserves the existing conditional theorem about blanking a selected row. That theorem still requires relating the changed bytes to the field decoder. [Package replay](../dedicated-package.py) · [Mutation theorem](../DedicatedDirectory.lean)

To replay the query equalities and geometry controls from the repository root with the pinned Lean 4.36.0-rc2 SDK and the built editor and theory packages, run:

```sh
base=$(lake --dir theory env printenv LEAN_PATH)
LEAN_PATH="$PWD/editor/proofs/.lake/packages/batteries/.lake/build/lib/lean:$base" \
  lean -DwarningAsError=true research/production-resolution-cache/directory-reader-comparison/DirectoryReaderComparison.lean
git apply --reverse --check research/production-resolution-cache/directory-reader-comparison/proof-only.patch
```
