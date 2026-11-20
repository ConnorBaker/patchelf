# Mapped version definitions: export-side retention

This successor adds the actual runtime VERDEF observation to `MappedRequirements.check` and a local auxiliary repair to the same production `finishForeign` path. It follows every elected i386 DYNAMIC role, maps each VERDEF header and first Verdaux name word, and observes revision, flags, masked index, hash and decoded name. It follows `vd_next`; it does not require or traverse `vd_cnt`/`vda_next`. `atRows` accepts the already-elected dynamic rows and pool for subsequent sharing.

The earlier raw VERSYM observation left a real hole. On the preserved fixtures, the dependency index also supplies the first version-definition name index. Frozen c7 succeeds but loses `answer@old.so`, including lazy and eager startup. The repaired executable preserves all three. The independent-runtime case puts VERDEF at a different mapped address from SHT_GNU_verdef. Identical hashes do not imply equivalent names: `old.so` and `old.t_` collide, yet the actual lookup switches; the new reader rejects that difference.

The repair policy uses the selected header's local auxiliary at +20, retargeting `vd_aux`. An already-correct auxiliary needs no write or exclusion. Changed words must avoid other declared owners, ELF/PHT/SHT data, positive-sized defined symbol payloads, and elected loader-write windows. Final checks reopen the actual emitted file. This is a sufficient policy, not allocation completeness. A watched already-equal local word is accepted; changed watched auxiliary/pointer words are refused by the repair. Public refusals can occur earlier in the old section parser and are recorded separately.

This is executable validation and finite native evidence, not a universal glibc refinement or source-useful success theorem. Inherited symbol-support acquisition remains pinned to 797e here; later GNU/SysV export-demand fixes belong to the combined owner. Invalid hashes, duplicate indices, other architectures and arbitrary loader environments gain no validity claim.

Reproduce on the built source revision with explicit paths:

```
python3 definition.py EDITOR QEMU SYSROOT --linked --out FRESH_SEEDS > result.json
python3 payload-controls.py EDITOR FRESH_EXTRA FRESH_SEEDS
```

`definition.py` and both tiny archives originate from root's immutable099744d2; the optional fresh output directory is the only harness extension. `DefinitionMain.lean repair SOURCE CANDIDATE` isolates the new guard from earlier public refusal; `check` compares the actual runtime observations. Run it through `lake env lean --run` in the built Lean project. Supplemental replay emits each `.candidate` for direct repair, plus `hash-collision.so`; compare that file against `FRESH_SEEDS/shared-out.so` with `DefinitionMain.lean check`. The generator changes `old.so` to the equal-hash spelling `old.t_`. `capture.py` captures actual compiler dependencies including meta imports and every transitive project binding, against the established797e parent. Existing imported-version `../replay.py` also passed unchanged on this executable.

Final source839d1758, native147844eb; 12 fresh reverse modules and73 whole-source/artifact-identical inherited modules, 1290 project binding checks,142 owned declarations with standard axioms. Main cone85/26244 physical/23497 nonblank, versus preceding imported quotient84/26125/23390: +119 physical/+107 nonblank. This extends coverage; it is not concision or retirement. Evidence is under `evidence/`; earlier failing receipts remain unchanged.
