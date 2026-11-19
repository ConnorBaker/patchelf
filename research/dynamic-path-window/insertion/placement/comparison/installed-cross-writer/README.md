# What does the same reader see after three writers set RUNPATH?

On the pinned installed AArch64 inputs, upstream patchelf moves the GNU hash and dynamic symbol tables. Its emitted pointers differ from the original, and the tables still give the same elected symbol and lookup answers. Production Lean and the two research writes leave those pointers unchanged. Each comparison below starts by reading the source and each output from its own ELF header. The ordinary writers used the exact same `--set-rpath` argument. [Input, writer, interpretation and output digests](results.json) · [Executable comparisons](ReadEntries.lean)

| Installed binary and request | Writers | Nonpath scalar projection | Full reference-aware comparison |
| --- | --- | --- | --- |
| bluetooth-sendto, `$ORIGIN/../lib` | upstream C, production Lean, research | C differs at GNU_HASH and SYMTAB. Both Lean writers agree. | All three pass, 127 DYNSYM records. |
| apt, `$ORIGIN/lib` | upstream C, production Lean, research | C differs at GNU_HASH and SYMTAB. Both Lean writers agree. | All three pass, 55 DYNSYM records. |
| true, `$ORIGIN/lib` | upstream C, production Lean | C differs at GNU_HASH and SYMTAB. Production agrees. | Both pass, 50 DYNSYM records. |

All eight return the requested path mode and bytes and retain ordered NEEDED names. All eight fail literal equality with the earlier entire ordered `DirectSpecification.pathMeaning` result. C inserts the path in row zero, as that specification requests, and has two changed pointer scalars. The Lean outputs put it after all nonpath entries. Projecting away path interleaving alone therefore gives five passes and three failures. The receipt retains the actual first differing nonpath ordinal, both scalar values, all selected path rows, counts and order digests. [Projection and positioning law](../path-order-projection/README.md) · [Pinned upstream insertion code](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1956-L1968)

## Replacing a pointer observation with a referent observation

`ReferencePath.Effect` reuses `CheckedGapInsertion.entries`, which additionally normalizes just DT_SYMTAB and DT_GNU_HASH. It retains the normalized path and ordered nonpath fields, both version-family meanings, the complete ordered DYNSYM semantic rows and equal selected GNU lookup answers for every query and eligibility predicate on symbol index and resolved role. Its meaning places no restriction on whether the hash table is empty, where either table lives, or what a historical checker returns. The `check` producer separately runs `readBoundary` on both files and returns a dependent proof of those actual interpretations and the effect. It compares existing output bytes. It does not prove a writer can produce them on a wider source domain. [Definition and dependent comparison](ReferencePath.lean) · [Existing normalized entry interpretation](../../../CheckedGapInsertion.lean) · [Resolved symbol meaning](../../../GNURoleQuery.lean)

`SelectedSymbols.select` elects DT_SYMTAB and DT_SYMENT, requires a unique DYNSYM at the elected address, checks its linked string pool, and maps its entire file-backed LOAD extent to the selected section offset. `SelectedHash.readGNUHeader`, `gnuGeometry` and `readGNU` elect DT_GNU_HASH and check the header and full mappings. Changing just the high byte of either tag value in the Bluetooth C output, preserving all section headers and table contents, makes the corresponding selector fail. A change to a selected symbol's size also fails comparison. Replacing the zero hash bucket with one rejects the sufficient producer. That rejection alone says nothing about equivalence of arbitrary nonempty tables. [One-byte controls and exact errors](results.json) · [Source-consistent reader package](../useful-public-insertion/README.md)

Upstream changes exactly two raw st_shndx fields in each file. The elected .init index changes from 11 to 5. The .data index changes from 22 to 15 on Bluetooth and true, and from 23 to 16 on apt. All non-index symbol bytes and resolved names agree. The section role includes its name, kind, address, flags and size. Both referenced ordinary owners have unique such roles in every measured file. Distinct sections with identical role tuples would need additional identity if a caller distinguishes them. An independent reader checks the unique section and full LOAD mapping for DYNSYM, VERSYM and GNU_HASH, and records the section widths and raw payload hashes. The raw VERSYM bytes and decoded readelf version requirements also agree. [Independent reader](tables.py) · [Per-file roles and digests](results.json)

Each genuine GNU section is 28 bytes with one bloom word, one bucket and no chain words. With a zero bucket, the actual lookup returns an empty answer whether its bloom test passes or fails. Lean proves this for all names and eligibility contexts, without reading a chain in the lookup. The existing capture nevertheless maps and reads an additional `4 × (dynsym count − first)` bytes after these 28 bytes. Consequently even this comparator requires extra readable backing on the selected profile. Separately, the older `checkedGNU` requires bloom coverage for every symbol from `first` onward. Its stricter validator rejects all these files, including the original files. The replay records this exact error on a fixed query independently from the effect. These are local object lookup results. A process-wide dependency provider uses additional objects and loader state. [Checked empty-table law](ReferencePath.lean) · [Independent compatibility observation](ReferenceMain.lean) · [Bluetooth native provider experiment](../real-nonempty-path/README.md)

## Reproduce and cost

Use the coherent imports from the [path projection build](../path-order-projection/README.md), the pinned Lean 4.36.0-rc2 SDK and mathlib checkout, and the exact input and writer hashes in the receipt. The two supplied research artifacts must also match. The harness preserves its sources, writes each output separately, compiles the checked comparison, audits its six declarations, and runs the negative controls in a new directory.

```sh
python3 replay.py --upstream "$UPSTREAM" --production "$PRODUCTION" \
  --research-bluetooth "$BLUETOOTH_OUTPUT" --research-apt "$APT_OUTPUT" \
  --bin-dir "$INSTALLED_BIN" --imports "$IMPORTS" --mathlib "$MATHLIB" \
  --lake "$LAKE" --out "$NEW_DIRECTORY"
```

The comparison adds 67 physical lines of Lean to the existing import closure. The two executable evidence clients add 52 Lean lines, and both Python files add 229 lines. This research package changes no production caller and retires zero production lines. [Replay and audit](replay.py) · [Receipt](results.json)
