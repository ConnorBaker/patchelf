# First providers in a stable package search

Upstream SHRINK and preservation of the first provider can disagree. On AArch64 glibc a leading empty directory gave the original program its working-directory provider (31). Upstream removed it and the call returned 79. A real ELF32 AArch64 DSO and an ELF64 AArch64 DSO share their machine field. Upstream retained only the 32-bit provider's directory for a 64-bit requester, which then failed to load. A previous missing file also changed upstream's treatment of a malformed candidate. The optional 23-case replay takes the pinned C++ executable and the broader Lean editor as its arguments. [Differential and native replay](upstream.py) · [Directory fold and provider predicate](../../../../editor/Editor/SearchPath.lean) · [Pinned upstream shrink](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1717-L1769)

For every name in the original NEEDED list, unrestricted shrink preserves the **first eligible directory**, including the case where no such directory exists. The theorem applies the running editor’s pure `shrink` calculation to the original bytes and reads the *returned bytes* again as colon-separated directories. It covers arbitrary bytes, duplicate names and directories, relative directories, and current-directory positions. [Proof at the emitted spelling](Read.lean#L84) · [Selected executable calculation](../../../../editor/Editor/SearchPath.lean)

Two inputs specify what the consumer knows. For each original absolute directory, eligibility for the given name must equal the stable probe on the exact joined filename. Eligibility on relative directories and empty components can be any fixed function of the spelling. On the selected byte scanner we additionally compare its **original** directory list with an independent `List.splitOn` reading of the original path. This finite syntax check can run before the edit. The theorem needs no probe on an invented directory and no premise about the emitted bytes. The check succeeded on both linked originals below. Universal agreement between the selected byte scanner and the independent reader remains unproved. The alternative splitter implements this equality by definition. [Original guard and theorem](Read.lean#L86) · [Alternative](split.patch)

The loop invariant tracks each requested name independently. Either the name is still pending or a directory already retained is eligible. An absolute directory that removes no pending names can be skipped without losing the first provider. Relative directories survive without a probe. A singleton empty component is rendered as a colon, which spells *two* empty positions. The proof establishes the same first reading even there. The emitted search may change multiplicity, as an actual subsequent cache build demonstrates. [Selection invariant](First.lean#L42) · [Rendering law](Read.lean#L36) · [Cache and working-directory observations](../component-suite/README.md)

## Linked packages

The driver links a fresh executable against two real DSOs. Independent copies in directories A and B return different integers. The source path visits an unused directory, A, B and A again. For each source, the Lean driver takes the original editor’s actual `--print-needed` names and probes their directory/filename combinations with `Editor.SearchPath.provider`. It checks the syntax guard, evaluates the pure shrinker using the resulting finite table and compares its spelling with the published file. The third NEEDED, libc, has no hit under those directories. The executable then runs against the selected DSOs. Printing the original path in the same command produced byte-identical output files. [Package generator](package.py) · [Actual eligibility and spelling](Check.lean)

| Original providers | Emitted path | Original and shrunk execution | Restrict to B |
|---|---|---|---|
| A and B each supply both DSOs | A | 17, 31 | 29, 43 |
| Only B supplies the second DSO | A, B | 17, 43 | 29, 43 |

The last column refutes unconditional preservation under explicit prefix restrictions. For ELF execution the experiment also relies on two readable, compatible DSOs and a stable loader environment. The theorem concerns the `Id` interpretation of the editor’s directory-and-name probes. Permissions errors, a changing filesystem, public ELF-file construction and general dynamic-loader success require their own statements. The native executable used here has SHA-256 `68f31e0690665445e89d584c5a2c3c79913b6cfbac7e2c6643e07f2372a04e74`. [Raw provider implementation and tests](../README.md) · [Current command reachability](../../../current-plan.json)

## Proof and product cost

| Pinned SDK and ordinary reader | Ordinary Lean lines | Proof-only Lean lines | First-provider source guard | Additional theory for proof |
|---|---:|---:|---|---|
| 4.29.1 selected scan | 3,234 | 183 | Compare original spellings | Mathlib SplitOn |
| 4.29.1 alternative split | 3,231 | 182 | Discharged by reduction | Mathlib SplitOn |
| 4.36.0-rc2 scan | 3,234 | 183 | Compare original spellings | Lean core |
| 4.36.0-rc2 alternative split | 3,231 | 182 | Discharged by reduction | Lean core |

The selected maintenance baseline including existing proofs is 3,809 physical Lean lines. Adding this theorem gives **3,992**. Its 87 lines in `First.lean` and 96 in `Read.lean` charge every local supporting definition, including the fold calculation, serialization and the independent reader. The 21-line test driver and portable replay are separate from the theorem. Holding other charged clients fixed would give **3,988** for the alternative. Full matched SDK migration also requires rebuilding those clients. On 4.29.1 the candidate introduces Batteries into the executable import tree while Mathlib remains proof-only. The direct native grew from 6,762,024 to 156,072,792 bytes in the separate runtime comparison. On the newer SDK the splitter uses core and adds 592 binary bytes to the scan at the same SDK. [Baseline accounting](../../../current-plan.json) · [Source changes for both SDKs](core.patch)

The earlier local filter calculation identifies which requests a probe consumes. The additional invariant and the round-trip for the actual byte rendering supply the first-provider guarantee. `List.find?_append`, `List.length_filter_eq_length_iff` and `List.splitOn_intercalate` supply the list algebra. Lean gained the splitter and its intercalation law in the 4.30 release series. The 4.29.1 build uses the established Mathlib theorem and the associated Batteries splitter. The newer proof changes the compiler’s elaborated accumulator from `MProd` to `Prod` and adapts existing library names and arguments. [Earlier proof](../FirstProvider.lean) · [Mathlib at the pinned source](https://github.com/leanprover-community/mathlib4/blob/5e932f97dd25535344f80f9dd8da3aab83df0fe6/Mathlib/Data/List/SplitOn.lean#L108) · [Lean core migration](https://github.com/leanprover/lean4/commit/1e4894b431)

## Replay

Set `PATH` to the matching Lean SDK. For 4.29.1, check out Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` with its pinned Lake dependencies and fetch just the required cache in that checkout. Then run from this directory.

```sh
(cd "$MATHLIB" && lake exe cache get Mathlib/Data/List/SplitOn.lean)
math_path=$(cd "$MATHLIB" && lake env printenv LEAN_PATH)
python3 replay.py --math-path "$math_path" --kernel --native "$SELECTED_PATCHELF"
python3 replay.py --math-path "$math_path" --split
```

On 4.36.0-rc2 run `python3 replay.py` and `python3 replay.py --split --kernel`. Both use core alone. The runner extracts the exact selected module from this repository, applies just the requested alternatives, compiles the reader and both proofs with warnings as errors and prints the axioms of `first_shrink`. The kernel audit gave only `propext`, `Classical.choice` and `Quot.sound`. The optional package check requires GNU cc and a glibc host. Each run deletes its temporary files. [Replay](replay.py)
