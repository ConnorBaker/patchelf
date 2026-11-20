# Actual allocating apt: source-qualified layout component

This extends the [allocator obstruction](../new-text-allocator-obstruction/README.md), on the same immutable f233 source and exact requested `$ORIGIN/../lib/pkgs`. No production source changes. The allocating normal command uses the legacy `replacePathBytes` / `encodeEditWith` path, not the rejecting class-placement branch.

`SyncLayout.lean` proves the actual custom address-tag synchronization satisfies the existing `ElfFile.DynamicLayout` relation for **any** entry rewrite. It reuses `DynamicLayout.splice`, `growEOFWith_produces_spliceRegionsDisjoint`, `ProgramTablePlacement.disjoint`, and `RelocateSymbols.disjoint` to extend Encoder's default-only layout lemma to the actual `encodeEditWith` synchronization. The capstone fixes `placed` to the actual `PoolGrowth.extend?` result: callers cannot substitute a different placement.

Applicability is the source-computed semantic edit's absent `lostMappings` mask, null section zero, and five pre-layout structural separations. No emitted-byte read, normalized-layout success, target checker or writer WP is a premise. This is a layout component, **not yet** a source-to-public/fresh-reader theorem. The six structural conditions remain supported-family conditions; this does not establish every valid source edit satisfies them.

The strict interpreter constructs the actual typed edit from the input and request. Here pool extension and `lostMappings` both return `none`, and all applicability conditions hold. It applies the theorem to return a proof-bearing normalized layout. The separately printed normalized disjointness decision is only a cross-check.

The exact real source provides an overlap discriminator. Section26 `.dynstr` grows from `[134320,136038)` to `[134320,136058)`; section27 DYNAMIC starts136040 and grows512→528 bytes. Thus the old sections are disjoint and the edited ones overlap by18 bytes. The encoder relocates the pool. Demanding the old layout remain valid would exclude this successful normal command. This is structural reader evidence, not a full ABI proof.

All8 declarations owned by the fresh module, including generated match auxiliaries, have only standard axioms. Strict compilation and finite execution exit0. Failed attempts and earlier successful formulations remain in the archive. The source-proving execution is a typed finite checker run on IO-loaded bytes, not a closed kernel-reduced theorem about this concrete file.

Costs: proof module64 physical/60 nonblank; diagnostic41/41; audit15/15. The proof imports the existing20-module PoolGrowth cone,13,715 physical/12,366 nonblank. The diagnostic additionally consumes the existing73-module CLI cone,23,822/21,296. These are retained project source costs, not newly authored code; SDK dependencies and Python replay are separate. No retirement or concision claim.

The warm f233 project artifact/source pins are in compressed input maps. This is not an independent cold production build or a new whole-parent ancestry verification. The original parent binding receipt is separately hashed. Reproduce using matching pinned artifacts:

```sh
python3 replay.py --project /path/to/f233/repo/lean \
  --lake /path/to/lean-4.29.1/bin/lake --input /path/to/original
```

The runner creates a new temporary directory, compiles only this proof module, audits it, and replays the actual source-computed geometry. It never executes the ELF or changes production artifacts. The exact source and request pins are in `receipt.json`.
