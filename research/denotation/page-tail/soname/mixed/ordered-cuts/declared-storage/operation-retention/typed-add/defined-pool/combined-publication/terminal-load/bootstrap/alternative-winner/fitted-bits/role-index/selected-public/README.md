# Indexed dynamic-string reads at the selected ordinary file entry

The positional change also works on selected executable source `92d3438f4` (integration `03b09da90`). Both section and mapped NEEDED can spell `libhiapi.so` at offset 31 while the old RUNPATH ends in a distinct copy at 144. Reading each dynamic entry's actual index lets the selected program reuse the old path span when both entries choose 31. Electing 144 in either role keeps the previous layout. This is an unselected comparison changing one Lean source file. [Actual patch](../exact.patch) · [Bound complete public graph](bindings.json.gz) · [Public outputs and native consumers](commands.json.gz).

The comparison executes the selected product's exported `main` by importing `Patchelf.Main`. Normal argument parsing uses `runFlags` with `process := true`, including `--output`. The original and destination are distinct. A refusal must leave the destination sentinel and source intact. The original package is then moved, both versioned calls are made through glibc, and a fresh link-map reader observes the loaded dynamic mode and NEEDED index. The unmodified selected native binary reproduced every archived result exactly. [Portable caller comparison](commands.py) · [Package generator and readers](../../string-origins/upstream.py).

| Original choice, linked / mapped | Canonical, selected → changed | Matching link, selected → changed | Published result in each mode |
| --- | ---: | ---: | --- |
| 31 / 31 | 262,545 → 196,977 bytes | 243,797 → 196,977 bytes | Changed layout on four edits |
| 31 / 144, 144 / 31, 144 / 144 | 262,545 → 262,545 | 243,797 → 243,797 | All twelve files byte-identical |

On all four disjoint edits the original-qualified `versionSlotFrom` converter independently produced the **entire** exact ordinary destination, followed by a fresh `MappedPathSet.check` and `validateBytes`. On all twelve other edits this converter refused with `versioned spelling shares changed bytes` while the ordinary command published. These are source-to-construction comparisons on the actual selected computation for the eight recorded originals. [Converter and full-output comparisons](converter.py).

All 16 edit commands succeeded. All relocated outputs returned package results 35 and 99 with no override. Adding the alternate provider yielded 71 and 113 in RUNPATH mode. FORCE kept 35 and 99. In all 32 process runs glibc reported the required tag and that original's mapped NEEDED index. Thus the source distinction changes realization size while preserving these requested and retained observations. Upstream behaves differently on the overlapping inputs and on FORCE when only the section tag changes. [All per-process results and source/output SHA-256](commands.json.gz) · [Upstream comparison](../../string-origins/README.md).

**Executable countercontrol.** The package also has a separate tiny AArch64 main that loads and tests a bit from reused string storage. All four observed edits match unmodified selected in full file bytes, exit, diagnostics and SONAME lookup. For disjoint SONAME backing, `x` publishes and the native exit changes from zero to one, while `abCdef` keeps zero. For shared backing, `x` keeps zero and `abCdef` refuses with `no reusable runtime spelling`. The latter admission on the later `15113183` research product does not transfer. The selected command has no package-specified bit consumer. The experiment does not prove preservation of arbitrary application reads or establish that an enrolled-bit edit has succeeded. [Native controls](commands.json.gz) · [Program entry and SONAME re-open](../../string-origins/upstream.py).

## Verification and cost

The selected native ledger records 146 module sources, 34,613 physical lines, 31,021 nonblank lines and 343 direct local imports. Applying the exact patch produces 146 / 34,612 / 31,020 / 343. The main source and complete CLI are included. The slot module goes from 861 lines to 860. The changed `versionSlotFrom` still returns the original shape, capacity, patch equation and enrollment of original version-resource reads. The existing 51-line `StringTable.overlap_iff` theorem also kernel-checks on this graph. It characterizes when two successfully read contiguous NUL-terminated spellings overlap given a positive old index and preceding zero. Adding it brings the two comparable graph sizes to 34,664 and 34,663 physical lines. Neither theorem derives the observed ordinary success for all originals of a stated public profile. The package results above are measurements. [Definition and source qualification](../README.md) · [Positional theorem](../Overlap.lean) · [Root declarations and axiom reports](bindings.json.gz).

The VM uses Lean 4.29.1 and the selected lean4-cli source. The verified `15113183` VM provides 128 subtrees whose sources and complete imported project dependencies agree with the selected program. Four product files differ from that donor. They and every affected reverse dependent were freshly elaborated, 18 modules in total. Each of the 146 actual direct import sets was checked in the single resulting prefix. The selected product has two fewer modules than the donor. The selected native executable is the unmodified archived comparator. The indexed executable interpretation uses VM code; there is no new AOT build or native speed measurement. [Source and binding reproduction](rebind.py) · [Checked bindings](bindings.json.gz) · [Donor reconstruction](../../ordinary-source/base.py).

With the paths to the donor produced by `base.py`, the pinned Lean SDK's bin directory, and the archived selected binary (plain or zstd), run the following. Preserve the result path until both commands finish.

```sh
python3 rebind.py "$NEW_DIR" "$DONOR" "$SDK_BIN"
cmp "$NEW_DIR/bound.json.gz" bindings.json.gz
python3 commands.py "$NEW_DIR" "$SDK_BIN" "$SELECTED_NATIVE"
python3 converter.py "$NEW_DIR" "$SDK_BIN"
```
