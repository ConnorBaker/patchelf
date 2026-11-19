# Standalone removal of a trailing runtime path

On a supported current executable, the program removes the path and preserves the order and meaning of every remaining active DYNAMIC entry. No saved original executable participates. The public equation is `meaning dst = .ok (DirectSpecification.pathMeaning none old)`. Both sides read their own ELF header, program table, DYNAMIC table and referenced strings. The old meaning and output executable are existential results of the theorem. The quantified assumptions concern the input alone. [Public theorem](sources/StrippedPathMeaning.lean) · [Executable admission and command](sources/StrippedRemovalSource.lean)

The request acts on an ordered list of entries. Each carries a tag, optional resolved text and scalar. For text-bearing entries and tags 5, 10 and 0x6ffffffe, the existing interpretation discards the physical pointer or extent scalar. Remaining numeric tags retain their scalars. The `none` equation removes all occurrences of tags 15 and 29 and keeps other entries in order. That equation holds for **every** list. This writer implements it for sources containing a sole trailing live path. That source restriction belongs to the writer. [Requested meaning and filter law](sources/StrippedPathMeaning.lean) · [Parent source catalogue and build](../../useful-public-insertion/README.md)

The implementation first calls the existing section-aware `DirectBoundary.readBoundary`. It then elects the last live entry and checks that it is the only path. The tag must follow the 64-byte header and its eight bytes must be disjoint from the program table and the mapped string pool. Under those conditions the existing writer replaces the tag with DT_NULL while leaving its value word untouched. Capacity, file length and all bytes outside the tag remain fixed. The proof derives the old header and PHT at the target, reads the shortened DYNAMIC prefix at its original mapping, derives the same pool mapping, and transports the source string reads. A second read of the output is unnecessary for the command. [Existing writer](../../trailing-path-removal/sources/TrailingPathRemoval.lean) · [Wire and reader proofs](sources/StrippedRemoval.lean) · [Public useful-source and entry theorems](sources/StrippedRemovalEffect.lean)

This accepts the stripped binaries below without looking for a static symbol table or a named GOT section. The source still needs the existing ELF64 AArch64 Boundary, including its section reads. The target proof covers runtime entries and their registered strings. GNU, section, version, relocation, external provider and page/protection observations require their own results. Unknown tag values may remain numeric. The byte frame preserves the **entire old path text**, including obsolete-only bytes visible to a raw Nix store-reference scanner. Deleting the active path does not provide store-reference cleanup. [Source qualification](sources/StrippedRemovalSource.lean) · [Exact target frame](sources/StrippedRemoval.lean) · [Finite observations](checks.json)

## Build and run

Use the pinned canonical 313-module bundle and matching successful build, Lean 4.36.0-rc2 (b35cb10c), and Mathlib 25af27fb. The portable builder checks the parent compilation inputs and every parent source and artifact, rebuilds the six additive modules, audits their owned declarations, and jointly imports the CLI and proof. The parent build and source tree are explicit inputs. Build from a checkout with the sibling trailing-path source and compiler present. [Parent bundle instructions](../../useful-public-insertion/README.md) · [Compilation pins](sources.json) · [Builder](build.py)

```sh
python3 build.py --parent-bundle "$BUNDLE" --parent-build "$PARENT" \
  --lake "$LAKE" --mathlib "$MATHLIB" --out "$BUILD"
"$BUILD/remove-rpath" INPUT OUTPUT
```

The command accepts arbitrary file arguments and writes the resulting ELF bytes after source acceptance. Supply a distinct output file to retain the input. A fresh output may need executable permissions for a native test. The two negative controls below check that an absent output stays absent and the contents of an existing output survive a refused request. [Command entry point](sources/StrippedRemovalMain.lean) · [Replays](replay.py)

## Adversarial controls and scope

The frozen production Lean executable at ce64dc3 produced genuinely trailing live paths on previously pathless native executables. The older synthetic trailing-path control replaced a nonpath cell. Keeping its origin separate matters when assessing the preservation of live metadata such as RELACOUNT. In the private-provider case the active RELACOUNT precedes the appended RPATH. These cases also differ from the research no-spare insertion that prepends a new path. [Production producer and source identity](../provenance.json) · [Provider fixture](../provider-choice/README.md) · [Previous trailing control](../../trailing-path-removal/README.md)

| Input | Removed text | Changed byte offset | Retained NEEDED count |
|---|---|---:|---:|
| Stripped true | absolute empty library directory | 65040 | 2 |
| Separately prepared true | `$ORIGIN/lib` | 65040 | 2 |
| Private-provider executable | `$ORIGIN/first` | 65336 | 2 |
| Reviewer-selected ls | `$ORIGIN/heldout` | 195496 | 3 |

On each case the portable CLI produced the expected independently checked byte frame, preserved its input's hash, left the path string bytes in place and dropped exactly one live row. On the held-out ls input the residual value is 1522, and old and new native `ls --version` output agreed. With the same private LD_LIBRARY_PATH, the original pathless provider program printed 22, its RPATH version printed 11, and the removal output printed 22. This discriminates an environment-dependent loader observation on this fixture. The generic theorem concerns ordered dynamic-entry meaning. [Exact source, output, tag and dependency records](checks.json) · [Provider selection replay](../provider-choice/native-after.json)

To regenerate, use the parent true replay and provider fixture generator. For the separate true and ls cases, copy the corresponding native executables, then use the pinned production command `--set-rpath '$ORIGIN/lib'` or `--set-rpath '$ORIGIN/heldout'` respectively. The absolute-directory true input includes the chosen directory in its bytes. Reproduce the recorded directory to reproduce its exact hash. Replay in a fresh directory.

```sh
python3 replay.py --runner "$BUILD/remove-rpath" --out "$CHECK" \
  --refuse "$ORIGINAL_TRUE" "$EDITED_TRUE" "$ORIGIN_TRUE" "$PROVIDER_RPATH" "$HELDOUT_LS"
```

The five new Lean files add 255 physical lines. The CLI project import closure has 94 modules and 11,893 physical lines. The public semantic theorem has 122 modules and 15,311 physical lines. The previous trailing constructor alone had 92 modules and 11,837 physical lines. Totals include project proof sources and exclude Lean, Mathlib, build scripts and reproduction scripts. No production source was retired. The broad source Boundary and its inherited import cost remain architectural liabilities for a runtime-only operation. [Measured sources and distinct caller totals](verification.json)
