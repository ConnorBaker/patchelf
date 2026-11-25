# Reading a scheduled DYNAMIC prefix from its original rows

A successful original read determines the result of prepending representable, nonzero-tag rows. The original may contain inactive rows after its first DT_NULL. The proof uses the existing encoder/inverse and scanner frame theorem. Lean’s `List.foldl_hom` connects the actual accumulator-based encoder to induction on the added rows. The existing `join_read` requires its stopped suffix to end at its first NULL. [Proof](PrefixRead.lean) · [Core fold law](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Init/Data/List/Lemmas.lean#L2812-L2814)

`proveWords` elects the named and mapped DYNAMIC site on both the staged and emitted file. It compares their formats and the complete scheduled table with the encoding of the two rows followed by the original bytes. From the original word read it proves the actual emitted word read without decoding the emitted words. RUNPATH and forced RPATH select tags 29 and 15 respectively. This proof covers path-first physical ordering. Placement and preservation of separate consumers remain caller obligations. [Source qualifier](ScheduledRows.lean)

Controls in four format configurations exercise ordinary and reversed rows, early termination, word overflow, a nonintegral tail and a missing terminator. Changing a byte in an inactive row after DT_NULL preserves the stopped read and violates the full-extent byte condition. This falsifies necessity of that sufficient condition. [Executable checks](Controls.lean)

The codec theorem and qualifier together cost 85 physical Lean lines and 4,761 source bytes. Specializing to the two applications this caller needs costs 74 lines and 3,979 bytes at the same qualifier type. The extra 11 lines and 782 bytes buy arbitrary list length. These are additional proof costs. The executable is unchanged. On 13 real originals, the integrated codec and the direct row-reading qualifier made all 26 admission decisions alike and produced the same 14 predicted files. Ten predictions matched the public winner. In the other four cases an earlier applicable placement returned different bytes. The registered production release excludes both experimental qualifiers. [Integrated costs and package observations](../inner.md) · [Two-row variant](two-only.patch)

With the candidate editor, its proof modules and JointWords on LEAN_PATH, copy these sources into a temporary directory, prepend that directory to LEAN_PATH, and run the following commands.

```sh
lean -o PrefixRead.olean PrefixRead.lean
lean -o ScheduledRows.olean ScheduledRows.lean
lean -o Controls.olean Controls.lean
leanchecker --fresh Controls
```

The fresh kernel replay of Controls succeeded on the joint command’s Lean 4.36.0-rc2 build. Both proof declarations use only propext, Classical.choice and Quot.sound.

For the specialized comparison apply `patch -p1 < two-only.patch` to the temporary sources and compile the first two modules again. The general controls print the arbitrary-length theorem’s axioms.

### Which flag does a successful pair expose?

The numeric editor uses the last FLAGS_1 row in the stopped sequence. `jointEffective` takes the exact three row equations of the two-row writer. The terminal policy inserts path and flag before the last original cell. The preceding policies add path and flag in either order. For an originally flag-free staged sequence each yields an enabled result from the actual `prefixWords` reader. Duplicate independent tags and the operand carried by DT_NULL are unrestricted. The lower-level lemma also admits disabled FLAGS_1 rows before the effective row. Its executable control exhibits a later disabled row that changes the answer. The staged absence and successful word equation remain caller obligations.

The separate proof and controls cost 38 lines and 2,092 bytes. They compiled and passed module kernel replay against the existing Lean 4.36.0-rc2 editor facets. [Proof and controls](EffectiveFlag.lean) · [Core reverse election](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/Init/Data/List/Impl.lean#L295-L297)
