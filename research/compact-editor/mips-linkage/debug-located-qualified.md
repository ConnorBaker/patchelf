# Located numeric DYNAMIC operations

The experimental broader command reads the elected DYNAMIC table and its VA together. FLAGS operates on the raw row list. On a qualified O32 source whose relative debugger row moves, DEBUG acts on the external cell's address. Subtracting the new row address gives its unique operand modulo 2³². The same `debugTransported` expression supplies the emitted stopped tape and the promised result. The indexed plan computes its payload from the original section, rows and chosen location. The original stop operand and dormant suffix can therefore be tested independently. [Three-file source change against b8efbf7d2](debug-located-qualified.patch.gz) · [Guest and stop-word replay](debug-rows.py)

The ordinary broader executable was `df5ee751e45df1a5b3cebfde1d7b61abfc018598cfeaf2ee9123e6ca1f44d37d` (9,032,408 bytes). The 79-job ordinary build and 152-job registered proof build passed, followed by a successful fresh kernel check of `Audit`. The decompressed patch was `928f4bb59b2ff2cba3e1c18ea1fe06452dd84151804f2e98d90ed281863b7dec`. Alongside the general successful-file `addDebug_located` law and the previous `SourceCut.debug` implication, the independent historical comparison `RawAgreement.flags` proves equality of the prior and new complete errors or bytes on every input. `RawAgreement.debug` proves this equality for all arguments with a successful original reading and either active DEBUG or no relative row. The inherited trace through the old missing-DEBUG writer excludes relative rows by its permission check. The latter trace is distinct from an all-input inclusion theorem for the old writer. The all-file reread bridge `debug_tail_reads_from` still assumes a successful emitted reading. The independently derived original grant is priced separately. [Historical comparison](RawAgreement.lean) · [Original-only source grant](DebugSource.lean) · [Prior source and domains](debug-rows.md)

The whole measured broader command with output adapter grew from 4,721 to 4,876 lines (255,758 to 264,613 bytes). Its registered proof closure with output adapter grew from 7,884 to 8,041 lines (445,807 to 454,702 bytes). The selected program changes only through the shared symbol module, from 7,165 to 7,176 lines (379,436 to 380,225 bytes). Its maintained closure grows from 7,896 to 7,907 lines (420,858 to 421,647 bytes). The union with both proof sets grows from 13,701 to 13,858 lines (763,313 to 772,208 bytes). These figures include the physical section-symbol correction and the unchanged public C++ adapters. They exclude the 77-line, 4,494-byte historical comparison retained here for replay and the independent source grant. [Cost convention](debug-rows.md) · [Original executable controls](debug-tail.md)

A GNU-linked application can reach its original `_DYNAMIC` through address-forming instructions after the owned symbol and elected tables move. A separately running application can observe the consumed RX padding. A guarantee for those programs must enroll the original address observations or use a construction that retains them. These controls rule out an unconditional default change based solely on the elected table, symbol and declared-object observations. [Compiled-root replay](debug-compiled-root.py) · [Original padding and registered neighbor](debug-rows.py)

Run the following from the checkout with the pinned Lean 4.36.0-rc2 SDK on PATH. The existing package replay in [debug-tail.md](debug-tail.md) takes the resulting executable through its own entry using `--public-tail` and `--absolute-debug-root transported`.

```sh
repo=$(pwd)
example=$repo/research/compact-editor/mips-linkage
trial=$(mktemp -d)
trap 'rm -rf -- "$trial"' EXIT
git archive b8efbf7d2 editor | tar -x -C "$trial"
gzip -dc "$example/debug-located-qualified.patch.gz" | patch -d "$trial" -p1
cd "$trial/editor"
lake build patchelf Editor.DynamicPrefixProof
lake env lean -DwarningAsError=true "$example/RawAgreement.lean"
./proofs/check
```
