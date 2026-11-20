# Reconstruct a file window using the requested width

On the production 754 source, a successful nominal LOAD lookup always returned the requested width. Its accumulator carried a full span for every matching row. A public RUNPATH proof used a 55-line module to recover that invariant after the loop. The isolated product change elects an origin and constructs the public span once, using the caller's width. Multiple matching rows still count separately, including rows with identical origins. The lookup preserves physical-file bounds, the partial-overlap check, the first diagnostic and zero-width behavior. The Linux page-origin reader used for overlapping rounded mappings has a different contract. [All-input proof and duplicate/empty controls at 086f2320](../../../lean-api-audits/backing-origin-equivalence/README.md)

The two-tree proof covers arbitrary program-field callbacks, tables, addresses, file sizes and queried lengths, with equality in Except String Span. The production NEEDED reader consumes the mapping. In the original tree the archived selector agrees by reflexivity with StoredNeeded.select. In the successor, substitution of the backing equality yields equality of that entire query, the auxiliary-requirements query and StoredNeeded.interpret for every input buffer. This includes errors, protected read spans, both string pools and the VERNEED auxiliary result. The comparison copies the original selector in a diagnostic module. It adds no imports to the runtime or public proof. [Checked consumer](SelectedCaller.lean)

The RUNPATH experiment reuses the same source predicate, actual path writer and publication theorem as the watched comparison. All 16 paired proof/command results match byte for byte, including four refusals and their diagnostics. The source reading its own program-header byte still exits 1 with the elected 464-byte DYNAMIC and requested raw FF path. [Watched operation and results](../occupied-path-choice/README.md) · [Result and audit hashes](observed/audit.json)

| Actual source cone, physical Lean lines | Original 754 | Origin-returning trial | Net |
| --- | ---: | ---: | ---: |
| Ordinary production Main | 22,838 | 22,843 | +5 |
| Watched runtime command | 7,902 | 7,907 | +5 |
| Earlier certified RUNPATH witness | 32,600 | 32,607 | +7 |
| Watched source-qualified operation | 32,987 | 32,944 | −43 |
| Watched proof witness driver | 33,015 | 32,972 | −43 |

The product module grows five physical lines. The previous public proof also needs a two-line net change in PoolRead for the origin accumulator. The watched proof removes the 55-line module and adds five lines directly to ObserveOccupied. The source-cone measurements exclude SDK, Cli package, C, archived comparisons and validation harnesses. The complete pair saves 43 lines where the recovered-width law is actually consumed. Runtime speed was not measured. [Full module counts](observed/cost.json) · [PoolRead patch](PoolRead.patch) · [Consumer patch](ObserveOccupied.patch)

The source-reverse build recompiled 66 of the 72 previous public research modules after rebuilding the product. Six retained modules have unchanged transitive source ancestry. The first incremental pass omitted the inherited LiteralDash.ir sibling. Restoring the original sibling allowed the complete graph to compile. The joined audit inspected 2,221 owned declarations with the standard three axioms. The portable replay starts from all 72 archived sources. Nineteen normal flag cases captured output/sentinel bytes and actual reader diagnostics, including 10 path and 9 NEEDED cases. Nine native NEEDED runs cover source and both outputs in each of three private provider cases. Applying the change to a newer production cut requires its own dependent-caller verification. [Import bindings](observed/proof-bindings.json.gz) · [Reverse closure](observed/source-reverse.json) · [Flag controls](observed/flags.json) · [Native results](observed/native.json)

## Replay

Use repository history containing 7542460b, 0a4fd0eb, cd538125, 8c3585d6 and 086f2320. In a clean worktree at 0a4fd0eb build the patchelf and Patchelf.Elf.ByteRoundtrip Lake targets under lean/ with Lean 4.29.1. The native watched fixture is AArch64 /usr/bin/true with SHA-256 a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88.

    python3 replay.py --product "$TRIAL/lean" --sdk "$SDK" --true /usr/bin/true --out "$NEW_DIRECTORY"

The runner reconstructs the previous 72 source files from published archives, applies the PoolRead change, checks every source hash, builds the closure, compiles the NEEDED comparison, then builds and exercises the watched witness and command. The separate two-world proof runner checks the original backing definition on its exact earlier tree. The additional flag runner accepts edge, ordinary and native NEEDED fixtures as distinct inputs and reports their byte hashes. [Archived source rebuild](../../verdef-cleanup/ordered-occurrences/joint-5318/host-successors/occupied-754/build.py) · [Additional flags](additional-controls/replay.py)

Run old-selector.py with --product pointing at the built 754 lean directory, --sdk and a fresh --out to check the historical full selector binding independently. [Original binding check](old-selector.py) · [Production import-cone census](observed/production-cone.json)
