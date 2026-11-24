# Admission of the registered named-path reader

For every source byte array, dependency replacement, ordered write list and requested path, a successful `TableTransport.retainedFrom` certificate admits `Wheel.retainedPath` on the same source, writes and path. Both certificates establish `printPath? (emit src ws) = .ok (some path)`. The implication has one premise.

```lean
theorem retainedAdmission {src old new ws path} :
    (retainedFrom src old new ws path).isSome → (Wheel.retainedPath src ws path).isSome
```

The source constructor already selected the original named DYNAMIC section and the linked string table. Their original selection equations recover the inputs of the registered reader. Successful original geometry also read a terminating zero at the last byte of a nonempty string table. This yields both the full file bound and the final zero in the extracted byte array. The ordinary section table, projected bytes, bounded writes and successful strict row scans then supply the remaining registered checks. Removing the final NULL row from the path observations preserves the ordinal of the selected RPATH and the NEEDED lookups on either side. [Original byte bound](NamedOriginal.lean) · [Reader admission proof](NamedAdmission.lean)

This comparison adds 66 and 178 physical Lean lines, respectively, above the source-publication and geometry-inclusion modules. It adds no executable or package fixture. The theorem proves one direction of admission for these two named-path qualifiers. [Source qualifier and package controls](../README.md) · [Shared geometry completeness and costs](../joined/README.md)

To replay, prepare the public proof workspace for product commit `1707d35e2c99a62d6bb8ca019fb0d80d106abc74` using the joined source-construction procedure. Use its `NamedGrowth` and `NeededGeometry` modules and build the existing `GeometryInclusion` module with Lean 4.36.0-rc2. Copy the two files in this directory next to the existing proof modules. Run the following commands using that workspace's Lean search path. [Joined replay](../joined/README.md) · [GeometryInclusion](../../../shared-resident/GeometryInclusion.lean)

```sh
lean -o NamedOriginal.olean NamedOriginal.lean
lean -o NamedAdmission.olean NamedAdmission.lean
leanchecker --fresh NamedAdmission
```

The check used the AArch64 Linux release build of Lean at `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`. The theorem's axioms are `propext`, `Classical.choice` and `Quot.sound`. [Reproduction hashes and kernel result](receipt.json)
