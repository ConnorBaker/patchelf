# Case31: bounded strings and a conditional shared word

`Capacity.lean` proves the discriminator using production `StringTable.lookup`, `ClassView.readRef`, `StoredRunpath.scalarAt`, and the existing enclosed-span read law. A successful bounded lookup requires `offset + returned.size < pool.size`, including space for its first terminating NUL. Consequently **no pool of at most228bytes can return the complete239-byte requested visible path** at any offset. This is independent of packing, text origin, suffix reuse or the writer's checks. It concerns the complete returned name, not a counted suffix after an earlier NUL.

The source pinned by `a72d0157` has SHA3613a05e…, runtime pool file2440+228, `DT_STRSZ` value228 at file65072+8, linked SHT_DYNAMIC64872+464, and PT_DYNAMIC64872+544. Its nominal `_DYNAMIC` symbol is an OBJECT at VA130408, size544, with file origin64872. The exact preserved operand is239UTF8bytes and has no NUL. `Check.lean` reopens the preserved bytes through actual `RuntimePathStop.read` and checks those reader facts; the symbol declaration is independently recorded by the existing case31 object-cause receipt.

`gold_coLocated` proves that retaining opaque bytes64872+544 fixes the **enclosed complete8-byte** production scalar to228. If a target still uses that scalar as its pool bound, its actual `readRef` cannot return the requested239-byte name. It is a conditional incompatibility of two enrolled observations. It does not assert that all realizations must keep DYNAMIC co-located with the nominal object, that the source can never be edited, or that the ordinary request inherently includes an opaque object watch. An independently requested raw watch is an additional retained observation. Moving the elected runtime table can remove this particular premise.

The whole-word condition matters. A retained prefix of208bytes reaches the end of STRSZ; a201-byte prefix reaches only its low byte. **The latter does not imply decoded size228**:484≡228(mod256) and can fit a larger pool. Thus the actual c49 refusal on a201-byte declaration is not proved necessary by this theorem. Root's separate ordinary-target discriminator exercises that distinction.

Revision scope is explicit. The compiled parent is1c9bcc72, and every project ancestor of the two imported roots is byte-for-byte source-identical in c49d2ae8 (12modules,3624physical/3183nonblank). `source-artifacts.json.gz` binds their exact source/artifact hashes. No product rebuild ran and no new independent original-binding audit is claimed. The c49 ordinary acquisition uses `initialObjects` with `readOnly=false` and rejects the original544-byte object because its owner section is464bytes, as recorded in [the source-acquisition diagnosis](../case31/object-cause.json) at6cc9c8a3. The previous1c9 read-only acquisition skipped that writable owner. The conditional theorem does not silently transfer those acquisition policies.

Six theorems compile warning-free on SDK4.29.1 and use only the standard axioms (propext, Classical.choice, Quot.sound). The literal check passes. An initial diagnostic incorrectly required linked/runtime extents to agree at544 and correctly refused; its corrected assertions retain the actual464/544 distinction. Added proof, literal diagnostic and replay costs are generated in `verification.json`; all existing decoder/proof dependencies are charged separately. No new scalar decoder, writer, shadow lookup or Mathlib import is introduced.

```
python3 replay.py --lean /SDK/bin/lean --imports /verified-1c9/lib/lean \
  --cli-imports /Cli/lib/lean --out /new/replay
```

The replay verifies exact12parent artifact hashes, extracts the already preserved case31, compiles the proof strictly and runs the actual reader. It needs no native editor build, provider libraries or guest execution.
