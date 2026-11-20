# Ordered NODEFLIB update laws

The twelve checked laws in [Ordered.lean](Ordered.lean) consume the actual `ClassView.flagPositions` and `noDefaultRows` helpers from production `b73011a2`. The scalar `setNoDefaultLib` writer uses these helpers; the duplicate typed-command route uses the same position selector. No alternative writer is defined here.

| Actual operation | Established law |
| --- | --- |
| One FLAGS_1 row | Select it once and enable NODEFLIB. |
| First, middle and last FLAGS_1 rows | Update the first and last; preserve the complete middle row. Other unselected rows retain their complete tag/value pairs, for arbitrary arrays and position lists. |
| No FLAGS_1 row | Select the spare index once and append FLAGS_1 with value 2048. Actual spare/ownership checks remain in the writer. |
| Already enabled endpoints | The row update is an identity even if the middle flag is disabled. |
| Actual `Format.rows` source decode | Its decoded endpoint table specializes to the same ordered update. This is a source-byte reader equation, not a target-success assumption. |

`enabled x` deliberately means `(noDefaultLibFlags x.toUInt64).toNat`. It includes UInt64 truncation. The kernel checks `enabled (2^64 + 1) = 2049`, which differs from OR on the unbounded Nat. No arbitrary-Nat preservation of other bits is claimed. Real wire-width conditions belong to the ordinary reader. A second checked discriminator shows that updating all three flag occurrences would change the deliberately opaque middle row.

This establishes helper/readback laws, not useful-source success of the complete flag command. The actual writer still elects compatible named/runtime DYNAMIC views, checks source ownership and spare capacity, and checks the emitted `Format.rows`. There is no source-to-public IO theorem, universal duplicate-tag ABI claim, loader adequacy claim, native replay or product-source reduction in this packet.

The single proof leaf is 107 physical / 94 nonblank lines including twelve axiom-audit commands. It imports the existing writer and the SDK UInt bitwise laws; no Mathlib dependency is added. All twelve audits use only `propext`, `Classical.choice` and `Quot.sound` (some use a subset). No declarations are retired. Exact generated counts and hashes are in [receipt.json](receipt.json).

Run against a coherent compiled product whose actual helper bodies match the recorded hash:

```sh
python3 replay.py --sdk /path/to/lean-4.29.1 --production /path/to/repo/lean --out /fresh/output
```

The replay copies the proof into its fresh output directory, treats warnings as errors, compiles one leaf, checks all twelve audits and records its direct compiler dependency hashes. This is not a fresh build of the whole imported product. The actual producer rebuilt its three affected targets in the established coherent production closure. The successful replay used an output directory containing spaces. An initial harness attempt incorrectly placed the input outside Lean's selected root and failed before compilation; copying that same source into the fresh root repaired invocation. Its failed log remains outside the repository; no conclusion uses that attempt.
