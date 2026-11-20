# Independent checked-converter review

Exact parent: `198b29cbe64292a5c16ab964292769cf92a3032d`, unchanged production `2e1ce7d0`. The independent replay authenticated all 165 selected source/artifact nodes, available facets, direct compiler imports and SDK bindings, rebuilt WholeVersion and its three affected clients with identical artifact digests, and kernel-checked ModeOutcome. This is a bounded research rebuild using authenticated production artifacts, not an independent cold production build. [Receipt](receipt.json) · [Compiler/kernel log](replay.log)

Both original split-role files qualified for `$ORIGIN/providers` in RUNPATH and forced RPATH modes. Each source-computed schedule has `(2629,87)`, `(131088,8)` and `(196624,8)` as its exact spans. A separate interpreted comparison checked the four emissions against the already recorded normal-command output files byte-for-byte (196,977 bytes each). No new native executable or loader invocation was run for this receipt. These are executions of a proof-bearing source qualifier, not closed concrete-file kernel membership proofs. [Qualifications](cases.log) · [Canonical bytes](bytes-canonical.log) · [Permuted bytes](bytes-permuted.log)

## Premises and endpoint

`OriginalComparison.checked` first calls the original-only `qualify`: original pool compatibility, selected old path/index/section, no GNU VERDEF in the legacy parsed section profile, different requested spelling, fitting exclusive slot, successful original schedule construction and finite byte license. Its `ElfFile` parameter is supplied by actual parsing in ModeCases and CheckOutput; an arbitrary caller-supplied record is not silently identified with a parsed file.

The stronger checker then acquires actual original class roles, derives unchanged selector and relocation geometry, qualifies original object/version/import support, and computes planned field/pool projections under the proposed assignments. No successful future path reader, version reader, retained observer or `MappedPathSet.check` is an input premise. `fixedPair.output`, `InputWorld.newRead` and the later target role equalities are derived proof fields: they are not additional executed target acquisitions. `originalSpan` projects the original span under a licensed schedule; source definition/import/record certifiers read original virtual records and license their support. The checked endpoint derives the actual pure converter result, fresh emitted path-name source, successful actual MappedPathSet.check, nonidentity, VersionReads and the enrolled byte frames.

This still requires successful original preflight and the bounded supported profile. It is not an arbitrary-ELF admission theorem, a complete ELF-validity theorem, or the ordinary runFlags/IO publication equation. In these four runs `plan.reads` is empty; semantic resources are independently enrolled by the stronger checker rather than inferred from that empty list.

## Projection challenge

The new role key retains world/role occurrence order, extents, mapping layers, decoded symbols, uses, rewritten pool meaning, and every nonpath DYNAMIC row in order. Requested path meaning/mode is compared separately through RoleOutcome; path rows are not simply erased from the required effect. FitSelectors proves the actual unique dynamic-coordinate query agrees on nonpath rows, including absent/duplicate errors. WholeVersion uses that fact for object, import and version consumers.

On the same canonical original, the old complete-row election succeeds for RUNPATH and rejects forced RPATH with `requires stable DYNAMIC rows`. The independently rerun old comparator used its own coherent prior FitJoin import prefix and no new WholeVersion client. The new qualifier accepts both modes, while still deriving the complete emitted semantic checker. This is a real mode-conversion restriction removed from the old comparison, not evidence of whole-domain equivalence. [Old comparator](old-comparator.log)

## Reproduction

Use the pinned SDK and production build plus authenticated parent research imports as documented in the [parent replay](../verification/replay.py). In a fresh directory:

```sh
python3 ../verification/replay.py --sdk "$SDK" --product "$PRODUCT_LEAN" --imports "$BOUND_IMPORTS" --rebuild WholeVersion --out "$OUT"
LEAN_PATH="$OUT/imports" "$SDK/bin/lean" -j1 --run "$OUT/source/ModeCases.lean" "$CANONICAL" "$PERMUTED"
LEAN_PATH="$OUT/imports" "$SDK/bin/lean" -j1 --run CheckOutput.lean "$CANONICAL" "$RUN_OUTPUT" "$FORCED_OUTPUT"
LEAN_PATH="$OUT/imports" "$SDK/bin/lean" -j1 --run CheckOutput.lean "$PERMUTED" "$PERMUTED_RUN_OUTPUT" "$PERMUTED_FORCED_OUTPUT"
```

All six file digests and the exact requested bytes are in receipt.json. The small additional CheckOutput driver is test support and not part of the proved converter cone. The parent retains the complete source-cost ledger; this receipt adds no production or proof declarations.
