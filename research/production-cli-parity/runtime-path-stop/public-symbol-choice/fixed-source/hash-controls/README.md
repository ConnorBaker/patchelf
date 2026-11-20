# Source-qualified mapped hash reads

The qualifier runs the selected ELF readers `MappedVersym.gnuLookup` and `sysvLookup` using the physical source reads they request. At each read, its callback elects a contiguous page-backed origin and checks the original bytes against the proposed assignments in that span. A successful callback returns the original bytes. The two refinement lemmas prove that the same successful traversal on the original and emitted files returns the same value. The SysV qualification also retains the independently declared `nchain`. The two proof modules have 108 physical lines on Lean 4.29.1. They are part of the calling symbol-name qualification. [Production readers](../../../../../../lean/Patchelf/Elf/MappedVersym.lean)

[The first control](HashGrid.lean) uses the existing GNU-ld DSOs and the real removal's proposed scalar writes. All 40 selected hash roles across six files and five page sizes qualify. All 40 also qualify when an assignment repeats the original value of the first header byte. Changing that same byte makes all 40 decline. On `exports-sysv-under.so` the declared cardinality is 1 and the reached bound is 4. On `hash-split.so` the GNU bound is 0 at 4 KiB and 4 at larger compatible page sizes. These are hash-role results. [Inputs and native effects](../../../../linked-path-extent-recovery/a2/runtime-name-counts/README.md) · [Complete readings](grid.log)

[The second control](HashStrength.lean) changes only a byte of GNU's bloom-shift field in addition to those removal writes. On the exporting DSO the reached bound remains 4 and the full lookup record changes. On the importing DSO the reached bound remains 0 and the full lookup record stays empty. The qualifier declines both because its header read covers 16 bytes. Protecting each requested span is therefore a sufficient condition, including cases where individual fields in that span have no effect on the returned value. [Matched readings](strength.log)

Run the two diagnostics with the calling proof modules on `LEAN_PATH`, a pinned Lean 4.29.1 `$LEAN`, and the existing generated DSOs in `$GRID`. The earlier [fixture replay](../../../../linked-path-extent-recovery/a2/runtime-name-counts/replay.py) produces them on AArch64.

```bash
"$LEAN" --run HashGrid.lean "$GRID/exports-both.so" "$GRID/exports-sysv-under.so" \
  "$GRID/hash-nominal.so" "$GRID/hash-shadow.so" "$GRID/hash-split.so" "$GRID/imports-both.so"
"$LEAN" --run HashStrength.lean "$GRID/exports-gnu.so" "$GRID/imports-gnu.so"
```

On the installed AArch64 `/usr/bin/apt`, the separate [RELA count control](CountEdges.lean) runs the joined `generalCounts` qualifier in its 64 KiB page model. Reassigning the original byte at offset 4120 qualifies. Flipping that addend byte preserves both bounds, 55 for main RELA and 54 for JMPREL, while the full relocation-span license declines. Changing a symbol ordinal at offset 4860 raises only the main bound to 61 and also declines. The symbol-name bound and the relocation's complete semantics have different byte dependencies. [All three source and emitted observations](count-edges.log)

```bash
"$LEAN" --run CountEdges.lean /usr/bin/apt
```
