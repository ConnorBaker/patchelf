# Actual encoder to one physical pool assignment

`Bridge.encode_pool_word` proves that the **actual** `Encoder.encodeBody` of
`ElfFile.updateSectionContent` with the fitting path rewrite equals the existing
`StoredNeeded.emit` with one NUL-inclusive physical assignment. The original
encoder is unchanged. This is a source-to-emitted-byte factorization, not a
second writer.

The proof uses production `9e5495de182db9f7df58538016358a496d88cf9d` and Lean
4.29.1. The separate typed-adapter and `encodeEditWith` normalization join is
owned by the fitting-slot caller; it is not assumed proved by this packet.

## Original-file premises

The source template's original `encodeBody` equals the original file. Its elected
section contains the source string-table bytes; the complete pool is file-backed.
The rewritten NUL-inclusive range lies inside that pool. Later active section
writes in the encoder's actual array order are bounded and disjoint from the
replacement range. Earlier writes may overlap: the pool write supersedes them.
These are conditions on the source/template and planned range, with no emitted
reader, target guard, future success or writer WP in applicability.

The lower `encode_replace` derives unchanged encoded size and serialized section
headers from source/planned metadata equalities. `encode_strtab` specializes this
to the production section updater. `encode_pool_word` uses the existing pool
rewrite frame law to restrict the full-pool content change to one physical word.
No arbitrary template is assumed to roundtrip: original `encodeBody e = src` is
an explicit source restriction, separately checked/proved by the caller.

## Cost and verification

New proofs are 235 physical lines: `Factor.lean` 188 and `Bridge.lean` 47.
Transferred existing `RewriteFrame.lean` and `RewriteSpan.lean` add 125 physical
lines, for 360 maintained proof lines in four modules. Audit and executable
controls are separate. No production declaration is retired; this is not a
concision result. The generated replay report gives the compiler-selected
production source cone, including elaboration dependencies, separately.

All four proof modules were freshly compiled against the established coherent
production build. Public factorization theorems use only `propext`,
`Classical.choice`, and `Quot.sound`. This additive replay hashes inherited
production facets; it does not claim a fresh production closure or independently
recertified historical artifact ancestry. No native executable is rebuilt.

`Controls.lean` distinguishes conflicting later writes, harmless equal-byte
aliasing, and an out-of-bounds replacement. The last control matters: `splice`
returns the original file when the complete word does not fit, while the actual
copy emitter can truncate, so omitting bounds would make the claimed equality
false. Interval separation is sufficient rather than necessary; equal-byte
aliasing may admit a larger profile.

## Replay

From a clean extraction, supply the pinned coherent production build and SDK:

```sh
python3 replay.py --lean /path/to/lean-4.29.1/bin/lean \
  --production /path/to/9e/repo/lean --output /new/replay-directory
```

The script requires exact pinned Git source bytes for every compiler-selected
project module, freshly compiles the additive leaves with warnings as errors,
and records source counts and imported artifact hashes. `receipt.json` preserves
the original successful audit and source hashes. `report.json` records the
executed portable replay's production inventory.
