# Source-cost correction: include meta imports

This additive correction supersedes the **whole source cone** label in historical receipt4e802a9. Original count script,42-file inventory, review and build/native receipts remain unchanged. The source-cost error is F6; the pattern remains open.

The old regex accepted ordinary `import` and `public import` but omitted actual `public meta import Patchelf.Elf.SchemaDSL` at Schemas.lean:35. Production4.29.1 `lean --deps` confirms SchemaDSL.olean, and the actual Schemas.setup.json lists its .olean, .ir and .olean.server artifacts. These are real compilation/elaboration inputs. The original parent binding audit already included them; no source-consistency or theorem failure was found.

| Exact root/source cut | Complete compilation-source modules / physical / nonblank | Ordinary-import-only modules / physical / nonblank |
|---|---:|---:|
| QualifyControls,d57bcba/f6 |43 /9376 /8373 |42 /8158 /7249 |
| NativePublic,c4ea4e6/3b |129 /33397 /30348 |126 /32060 /29122 |
| CertifiedWitness,c4ea4e6/3b |131 /33477 /30420 |128 /32140 /29194 |

VERDEF adds SchemaDSL1218physical/1124nonblank to the old count. The two legacy roots additionally need SpliceSimproc100/87 and SpliceSimprocAttr19/15. The explicit research-only NativePublic54/5814/5353 and CertifiedWitness56/5894/5425 counts are unchanged. Those narrow counts must not be presented as complete project source cones. SDK sources remain outside project totals and are separately identified/hashed.

These are source inventories, not linked executable size or per-theorem declaration cones. Meta code runs during elaboration to produce ordinary declarations; its compilation-source cost is real. Ordinary-import-only totals do not prove executable cost: ordinary modules also contain erased proofs, and source/module membership does not measure generated-code reachability. No new executable-size claim is made.

`compiler-source-cone.py` is the reusable replacement: it recursively asks the pinned compiler `--deps`, resolves every actual non-SDK artifact against an explicit module/source catalogue, records source+artifact hashes, and rejects unregistered non-SDK dependencies. A source-header regex only labels compiler-selected edges for the secondary ordinary/meta breakdown. Unknown labels remain in the complete cone; neither regex nor labels can silently omit a compiler dependency. Every edge in these runs received a known label. This fixes the member-selection bug instead of adding1218 by hand.

Reproduction takes explicit `--lean`, `--catalogue`, repeated `--root`/`--imports`, `--cwd` and fresh `--out`. The two archived catalogues and result directories preserve exact inputs/commands/raw dependency logs. These are dependency queries on the established source-consistent parents, with no cold build or fresh proof claim. Corrected generated results and source classifications are in correction.json.
