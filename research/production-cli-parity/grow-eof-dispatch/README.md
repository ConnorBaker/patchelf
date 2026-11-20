# One output law for the default growing layout

Nine production theorems now prove their own property of an actual `growEOFWith pageSize? e` by supplying proofs for its possible outputs. The identity case supplies `layoutAlreadyValid e = true`. Adding a LOAD within the original program table supplies `canAddFreshPtLoad e = true`. Splice disjointness and loadability consume that evidence. An accessor such as `dynstr` simply uses equality for each output. The eliminated eight repetitions included explicit reconstructions of the page-alignment and extension decisions. The implementation still makes those decisions.

The public theorem statements and runtime definitions are identical across each pair. These statements concern the default `loadGrowth := none`. The masked producer has additional permission and BSS conditions. This change proves no new source acceptance or ELF meaning.

| Pair | Production parent | Proof-only successor | Receipt |
| --- | --- | --- | --- |
| Corrected compact placement | `3b5f6f9` | `95e2c7b` | [Original](original.json) |
| Raw path and GNU version integration | `f6bdbde` | `040cd58` | [Merged](merged.json) |

Both changes reduce `GrowEOF.lean` from 4,704 to 4,497 physical lines and from 4,393 to 4,191 nonblank lines. These counts include documentation. The nine callers retain their branch-specific proofs. On Lean 4.29.1 the generated C drops four obsolete private match-splitter functions and their four prototypes. The remaining generated C is byte-identical to its respective parent. Each pair also produces byte-identical complete linked executables. The two parent executables differ from each other.

The original comparison ran repository cases 53 and 54 on both executables. A synthetic BSS-heavy input emitted SHA-256 `37314175fdfffc6b1c8282d446f8fd029d92ff4e3bdb2a3fa75636f9501d3f80`. The relocated x86-64 coreutils `ls` emitted SHA-256 `2af1b3b0cd2911552d8639305f9b60138104dbb5c7627200f7ad6f7bd9640f3e` and executed through QEMU. The merged comparison uses complete executable identity for the existing [combined production controls](../gnu-raw-integration/README.md). Downstream proof modules outside the production package require separate compilation against the successor.

The merged source review rehashed all 4,191 compiled project import bindings from the established parent. The proof-only successor had 4,254 actual bindings across the project, including the explicitly built optional self-test. The verifier matched 2,910 to fresh artifacts and 1,344 to their inherited parent and original compilation paths.

The source and compiled import graphs both selected 25 library/CLI modules. All 25 rebuilt in each successor. We also compiled the non-Lake-target `tests/GrowEOFStale.lean` and `AxiomCheck.lean`. The nine changed theorems and their private eliminator use only `propext`, `Quot.sound` and `Classical.choice`. The changed source compiles without warnings at the default heartbeat limit. The extra, nondefault `SpliceSimprocTest` module has four pre-existing unused-variable warnings, confirmed against the parent. An exploratory generic proof using a broad `split` selected the optional growth or page-size match before the intended conditional. A second formulation timed out at 200,000 heartbeats. Applying the conditional elimination law directly to the output avoids reconstructing the condition.

## Replay

Use the Git repository containing the commits above and Lean 4.29.1, with its matching C toolchain and the lean4-cli revision in the committed Lake manifest. Set `evidence` to this directory and `work` to an empty directory outside the repository. Run the commands separately for each pair using its full `successor` hash from the linked JSON. The following procedure performs fresh builds in both worktrees. The recorded runs instead used verified parent artifacts and removed all source-reverse artifacts before building each successor.

```sh
set -eu
git worktree add --detach "$work/parent" "$successor^"
git worktree add --detach "$work/successor" "$successor"
(cd "$work/parent/lean" && lake build)
(cd "$work/successor/lean" && lake build Patchelf patchelf +Patchelf.Elf.Tactic.SpliceSimprocTest) >"$work/build.log" 2>&1
(cd "$work/successor/lean" && lake env lean "$evidence/Audit.lean" &&
    lake env lean tests/GrowEOFStale.lean && lake env lean AxiomCheck.lean)
python3 "$evidence/check.py" --repo . --successor "$successor" \
  --parent-lean "$work/parent/lean" --successor-lean "$work/successor/lean" --log "$work/build.log"
```

The verifier checks actual on-disk source against each Git revision, source-reverse closure against Lake setup imports, actual project artifact bindings, generated C and full executable equality. It requires the input build paths recorded by Lake to remain available. Fresh builds will count all current bindings as freshly compiled, and linker/toolchain differences may change executable hashes. For recorded merged-build provenance, the optional `--parent-records DIR` also verifies the pinned integration's original source and compiled manifests and their transitive binding paths. The three parent manifest hashes are in [merged.json](merged.json).
