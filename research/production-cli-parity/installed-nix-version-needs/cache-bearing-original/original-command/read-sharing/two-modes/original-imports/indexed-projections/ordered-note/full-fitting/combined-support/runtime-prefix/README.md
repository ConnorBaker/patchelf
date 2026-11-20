# Source runtime bytes across a split-file trailer

This is the narrow source bridge missing from the counterexample `0e6b3b7d5`. Same layers, same VERNEED root and an unchanged file prefix do not imply the same runtime version requirements. The actual reader can observe a previously implicit zero as a newly present file byte. No writer/product/native build changes are made here.

`SourceRuntime.Window body full v layers addr n` is an independently executable sufficient source profile. `window` inspects only the original split body, original complete file, selected source layers and reached record address. It never reads an emitted candidate:

* **Affine:** the actual ordered `pageOrigin` returns offset `off` and `off+n <= body.size`. `contiguous` proves equality of the actual two `runtimeBytes` results by original prefix equality. Page offsets are retained, not reconstructed from LOAD end bounds. `contiguous_frame` also transports the existing body `VirtualFrame` to the full source through `Prefix.license`.
* **Fallback:** both source affine-origin queries fail; the actual reader's word/size guards hold. At every byte, the two actual `initialOffset` queries succeed and their selected source byte values agree. Different physical origins are allowed, including implicit zero versus a newly present zero byte. The proof consumes the same ordered range loop as `runtimeBytes`.

This profile deliberately declines an old-fallback/new-affine switch. It is sufficient, not a necessary characterization of equality. Declared LOAD file ends alone are not its premise.

`SourceRuntime.role` reuses the existing `RolePool.role_ok`, including its descriptor-count/fuel monotonicity. A successful original chain plus one Window for each reached source record yields actual full/body `PathVersionNeeds.role` equality for the **same selected role pool and root**. It does not derive independently acquired role-pool equality or first-NUL lookup agreement; the fitting-demand owner retains that obligation. Successful `versionResources` already provides the body role's successful source chain via the existing `FitRights.role_entries`; it does not automatically provide the new Window conditions.

`SourceRuntime.split` obtains `Prefix` from the actual existing `SplitBodyBytes.splitBodyBytes`; no additional whole-file comparison is required. The old `SplitBodyBytes` source is referenced at `../SplitBodyBytes.lean`, not copied.

## Controls and verification

Strict Lean 4.29.1 compilation and kernels for `RuntimeCases` and `RuntimeBody` pass with standard axioms. All 65 selected transitive project source/facet pairs and direct bindings were checked against the coherent 45f65e969 shared parent. Product remains f8fa943310f877a8752c96dbe7a520b27d9ce32e.

The actual 40-byte trailer discriminator gives `(true,false,true,false)`: appended-zero Window admitted, appended-two Window declined, zero demands equal, two demands equal. Two finite examples kernel-check the Window classifications. Both actual runtime-role readings are evaluated, not inferred from the classification.

On the original installed CLI, actual source role acquisition finds 10 roles, 40 parent entries and 280 reached records; all 280 actual affine origins fit within the body. The DSO gives 10/50/350/350. All independently reopened full/body demands agree. Thus the affine source condition is nonvacuous on both installed inputs, despite rounded pages covering the trailer. Input hashes are in `verification.json`. These controls acquire original body roles; they do not certify a full final emitted-file/public command.

## Cost and replay

Four new proof/qualifier sources: 185 physical /171 nonblank lines. Test driver: 51/47 separately. The actual role corollary cone is 60 modules/19,232 physical/17,233 nonblank versus existing RolePool55/18,874/16,910. Its +358 physical consists of 140 new lines and 218 existing lines newly imported for VirtualFrame. This is added source coverage, no concision claim. Exact other cones are in `cost.json`.

Rehydrate the existing coherent parent and its combined-support `SplitBodyBytes` facet, then:

```
python3 replay.py --base /path/to/shared-parent --extras /path/to/combined-support \
  --sdk /path/to/lean-4.29.1 --fixture /path/to/cli-cached --fixture /path/to/lib-cached
```

Only five small leaves rebuild, in one automatically removed RAM directory. The script checks parent source/facet/bindings, rebuilt facets and imports, kernels, and source controls. No duplicate production closure is built. The replay script is supplied for independent use; the recorded verification is the original strict compilation/kernel/control run, not a second clean replay claim.
