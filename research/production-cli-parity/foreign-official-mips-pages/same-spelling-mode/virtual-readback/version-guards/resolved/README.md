# Preserving the resolved version of each imported symbol

An existing-spelling RPATH/RUNPATH change can overwrite a halfword read as a version index because the ELF tables can overlap. The selected version meaning pairs each symbol with its actual requirement, subject to the ELF reader’s rules for exact and imported references. A source witness can therefore admit a changed halfword when both indices resolve to the same imported request. [Symbol observations](source/ModeSymbols.lean) · [Original assignment and per-symbol resolution](source/AssignedBindings.lean)

The executable proof factors the actual SysV symbol reader at its VERSYM read. It interprets the hash, relocation demands, symbol extent, names, exported objects and version-pointer origin using the original reads. It then constructs the bytes for the elected version window from the original bytes and tag assignments. The fresh-reader theorem connects this value to the exact output. For each ordinal it compares the selected binding, including the provider, version name, hash and hidden state. Finally it combines those values with the other production observations in the order of the original mapped roles. The existing source admissibility restrictions on GNU hash, VERDEF and relocation-family coverage continue to apply. [Executable symbol interpretation and equality to the selected reader](source/ModeSymbolInterpretation.lean) · [Assigned-window theorem](source/AssignedSlice.lean) · [Role projection](source/ModeVersionRole.lean)

The raw-window inclusion lemma establishes that every successful old protected read also succeeds under the assignment reader with the same bytes, including split and zero-filled reads. Identical version tables always pass the per-symbol check. These two theorems establish inclusion for the replaced resource. The controls exercise inclusion at the class entry. [Source inclusion and reflexivity](source/Inclusion.lean)

On the input where 15 and 29 resolve to the same imported version for symbol 6, both modes qualify. Setting one bit in only the second auxiliary hash changes the selected request and the same tag change now refuses in the source qualifier and in the actual class writer. The old exact-reference and unread-high-byte controls keep their outcomes. The classification depends on an actual imported symbol and its selected request. [Original controls](controls.log) · [One-bit hash discriminator](distinct.log) · [Input construction](../replay.py)

| Source criterion and dependency selection | Project modules | Physical Lean lines | Direct project imports |
| --- | ---: | ---: | ---: |
| Raw version halfwords and prior growth dependencies | 116 | 24,132 | 217 |
| Same raw rule and only the reached interpretation | 91 | 21,830 | 176 |
| Resolved version requirements and reached interpretation | 92 | 21,901 | 177 |

The 2,302-line reduction in the middle row comes from isolating the used reader and transport laws from historical placement code. Supporting resolved imports costs 71 lines in that matched comparison. The production source is the same f400 class setter in all three. Keeping the previous and resolved source inventory together costs 24,737 lines, 605 more than the earlier proof alone. The resulting complete ordinary file command is measured separately. [Per-source compiler census and inventory](cost.json) · [Resolved bindings](resolved-bindings.json.gz)

Run the parent replay with `--profile resolved` for the resolved proof or `--profile slim` for the matched raw-resource comparison. The unchanged default reproduces the archived raw proof. All profiles use the same bound product and original fixture generator. [Replay](../replay.py)
