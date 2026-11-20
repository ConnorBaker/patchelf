# RUNPATH with runtime-associated dynamic symbol names

Setting RUNPATH on an admitted pathless file yields the requested sole tagged path and the old ordered nonpath string references. It also preserves the ordered names of every symbol in the runtime-associated DYNSYM extent selected and counted by the section table. The reader distinguishes `NoName` from a nonzero index that denotes an empty string. It runs separately on the original and emitted bytes. The theorem covers both existing pool text (including suffixes) and a previously vacant string-pool tail. [Executable observation and effect](SymbolChoiceSource.lean) · [Construction and source-domain equivalence](SymbolChoiceStages.lean)

Runtime DT_SYMTAB selects the address. The reader elects the unique SHT_DYNSYM at that address, checks the 24-byte entry width and whole-record count, and follows its numeric section link to a STRTAB. DT_SYMENT, DT_STRTAB and DT_STRSZ must agree. The program table must map both complete extents to their elected offsets. The target reruns these elections. Another DYNSYM at a different address can coexist. [Runtime inputs](RuntimeSymbolBindings.lean) · [Section election](SectionSymbolNames.lean) · [Association and public name reader](RuntimeSymbolSelection.lean)

The file's section declaration supplies the number of symbols observed. Shortening that declaration to three entries drops ordinal 3 from the reader even when an actual JMPREL relocation still names ordinal 3. A changed unenumerated name is then compatible with this theorem. Full relocation referents, full ELF validity, GNU lookup, versions and dependency scrubbing remain open here. The fresh branch retains its prior runtime DYNAMIC capacity profile. Full SHT_DYNAMIC capacity is a separate obligation. [Independent controls and review](../runtime-symbol-runpath-choice-independent/README.md)

## Source applicability

`accepts_iff` characterizes the union of each original source resource profile with its own clearance for the new observation. Both branches start with the same source-derived context. The stored branch protects against its 16-byte DYNAMIC row write. The fresh branch also protects against the new CString including its NUL. Both protect the source SHT, selected symbol rows and each selected name through its own first NUL. Numeric non-overlap is a sufficient realization policy. The source witness needs no target read, target validity check or writer success. Internally the fresh command gets its source pool from the existing writer's captured old payload. It can compute a candidate before the stronger guard refuses publication. [Source clearance](SymbolDataClear.lean) · [Actual row and name reader](SymbolDataFrame.lean) · [Actual branches and emitted runtime selections](RuntimeSymbolBranches.lean)

The chooser attempts stored first, then fresh after any stored refusal. A rejected fresh attempt returns its own diagnostic. The stronger qualifier leaves the original nine-role runtime caller available with its wider domain. The two public branch-to-effect adapters have the original proof bodies. The previous source package retains its original proof source as a SHA-checked archive. [Path reader and shared adapters](../runtime-runpath-choice/RunpathChoice.lean)

| Input and request | Actual outcome |
| --- | --- |
| Installed apt, `$ORIGIN/lib` | Fresh tail; all 55 names and six nonpath references preserved |
| Installed bluetooth-sendto, `$ORIGIN/../lib` | Stored text; all 127 names and eight nonpath references preserved |
| Installed apt, `libc.so.6` | Stored and fresh each satisfy the stronger contract; different bytes, same public observation |
| apt with symbol 3 pointing to vacant byte 1691, `$ORIGIN/lib` | Fresh would change a named-empty symbol; refusal preserves the destination sentinel |
| apt with symbol 3 pointing to vacant byte 1693, `libc.so.6` | Stored succeeds and preserves the named-empty symbol; forced fresh refuses |

These two perturbed files change the four-byte symbol-name field in a copy of the SHA-pinned input. The reported results come from the public reader and setter. The independent replay also exercises both individual policy commands and the chooser. [Runner](SymbolRunpathMain.lean) · [Replay](replay.py) · [Actual inputs and results](controls.json)

## Reproduce and measure

From this package, use the pinned Lean 4.36.0-rc2 and initialized mathlib checkout, the directory of the exact installed ELF inputs, a new build path and a replay output directory. The shared builder resolves checked-in sources and archive members, validates the source catalogue, and by default builds every selected dependency. For incremental verification, also pass an established consistent `--parent-result` and its `--parent-olean` directory. [Builder](../runtime-runpath-choice/build.py) · [Pins, complete project cones and affected module audits](build.json)

```sh
python3 ../runtime-runpath-choice/build.py --catalogue build.json --lake "$LAKE" --mathlib "$MATHLIB" --out "$BUILD"
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$BUILD/imports" --bin "$ELF_BIN" --output "$REPLAY"
```

Nine new Lean files total 616 physical and 552 nonblank lines. The public strong CLI imports 169 project modules totaling 18,865 physical and 17,105 nonblank lines, versus 159 modules and 18,187/16,492 for the existing path-only CLI. The joint publication includes that original CLI as its changed ancestor's reverse dependent, bringing the inventory to 170 modules and 18,882/17,121. The reproducibility runner is 83 Python lines outside the Lean source counts. The separate selector/data proofs and command add semantic coverage with zero production retirement. Both the stored branch and the strong source context currently parse selection data, and the fresh reader additionally decodes its old payload. These results establish no whole-program concision or speed improvement. [Exact costs and source membership](build.json)
