# Source-only path-role acquisition after cache erasure

`CacheRoles.acquireSource` consumes the actual original `Ready src e` cache-erasure plan and returns a value `t` with proofs of the actual emitted `pathNameSource` result and `t.view = a.v`. Its executable checks read original bytes, projected source fields, and permitted-write resources. They do not call an emitted reader or validator. This packet changes no production source.

The eight canonical files in `source/` total **455 physical / 433 nonblank lines**. The separate diagnostic `SourceMain.lean` costs 10 lines. It checks the original/source-constructed values; both installed cache-bearing Nix inputs admitted. Their finite `sameMeaning=true` and `samePolicies=true` observations are **not** a generic cross-layer meaning/policy preservation theorem. Original/full-to-body trailer transport, versions/imports, relocations and objects belong to separate proofs. No whole public command claim follows from this leaf.

`receipt.json` records exact original source/artifact/direct-import hashes and input hashes. The original checks were strict Lean 4.29.1 compilations at the default heartbeat limit, followed by `leanchecker SourceAcquisition`; this was **not an independent cold build**. `logs.json.gz` preserves selected passing and failed development evidence. Earlier monolithic loop factoring and enlarged-heartbeat diagnostic attempts are not selected.

Replay only these leaves against the *original source-consistent parent* imports. The script rejects changed compiler, source or parent bindings before each compile, and checks every fresh artifact against the original digest:

```sh
python3 replay.py --sdk /path/to/lean-4.29.1 \
  --imports /path/to/cache-erasure-parent:/path/to/forced-f8-parent \
  --out /tmp/acquisition-replay
```

Add `--cli /path/to/cli-cached --lib /path/to/lib-cached` to repeat the source-only original-file controls. Those inputs must match the recorded digests. The import roots and SDK are explicit parameters; historical absolute paths in the receipt record provenance only. No ELF fixture, production binary or dependency artifact is copied here. Replay does not build a native product or rerun suites.

Successor generalized acquisition clients should reference these canonical copies for source-identical leaves and list changed successors explicitly. They must rebuild the affected proof reverse closure rather than shadow revised ancestors under old artifacts.
