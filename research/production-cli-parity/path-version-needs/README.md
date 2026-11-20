# Re-elected version requirements during path SET

The actual `MappedPathSet.checkElected` now checks version requirements before a
candidate wins; `PathOccurrences.check` also checks multi-occurrence results.
Both consume the already acquired original and target `PathNameSource`. The
integration owner supplies the final Flags publication call using its existing
emitted source acquisition. This packet does not claim that additional Flags
join or a new native build.

`PathVersionNeeds.atSource` observes every numeric GNU VERNEED section through
its own linked string pool and every elected runtime role through its own LOAD
mapping and string pool. It compares ordered provider names, revision and ordered
auxiliary `(hash, flags, raw version index, name)` values. Coordinates, record
packing and unused bytes are excluded. The shared `StoredNeeded` logical
record decoder is used by both the traced section reader and mapped reader.

The mapped reader elects each byte at its virtual address through existing
`runtimeBytes`; a record may cross LOADs with different physical origins.
ELF32 retains its 32-bit exclusive-end limit; ELF64 uses its actual word width.
The old foreign mutation adapter retains its narrower contiguous writable-site
policy. Section parent counts use `sh_info`; runtime traversal follows
`vn_next`, including when `DT_VERNEEDNUM` is zero, matching the existing mapped
reader policy. Missing runtime VERNEED yields no demands. Malformed nonidentity
reads refuse. An exact byte identity is accepted by the component's proved
`check_identity` law; this does not bypass other caller checks.

This is declaration retention. It does not establish symbol-ordinal/VERSYM
association, VERDEF retention, provider resolution or loader equivalence.
The independent [symbol association counterexample](../runtime-path-stop/version-symbol-association/README.md)
shows that a one-halfword VERSYM change can preserve this observation while
changing a native result. That is a sufficiency limitation, not evidence of
corruption by this setter. Source-qualified whole public useful success remains
a separate producer proof; successful checks do not establish it.

## Frozen checks and source cost

`cb-evidence.json.gz` records exact source and all available Lean facets for the
31 actual source-reverse compilations through `PathOccurrences` on cb0cfbd6.
All compiled strictly on Lean 4.29.1. Retained modules came from established bba;
this prefix ledger is not a new whole-product transitive binding audit.

All 26 cb checks pass: two actual damaged Nix outputs refuse; four repaired or
canonically repacked comparisons accept; six actual dd6 published Nix outputs
accept; two isolated low/high version-table controls accept; and twelve
high/low-VA split-record cases accept across cuts 4/8/12 and physical gaps
0/64 KiB. Reports retain each actual stdout and exact input/output hashes.
Native execution evidence belongs to the independent fixture/production owners.

The selected iterative auxiliary walker (1ea6dca8 plus named-argument correction
30fd3c01, locally fb6552fc/13f4d27b) is kernel-proved equal to cb for arbitrary
inputs by its independent owner. It removes one product line and avoids an
observed interpreter stack failure at the valid 65,535 auxiliary count. Native
stack behavior was not measured. Seven affected modules were strictly rebuilt;
`final-reader.json.gz` pins their source/facets and the actual high-VA full-caller
smoke replay. Earlier cb results are labeled with their original source, rather
than silently relabeled as new executions.

`source-costs.json` inventories exact Git source. The parsed project import cone
of `PathOccurrences` grows from 83 files / 24,538 physical / 21,917 nonblank lines
to 84 / 24,650 / 22,017. These mix executable code and proofs and are static
project import counts, not a compiler-discovered meta-dependency or binary-size
claim. No whole-port concision or runtime speed claim follows.

## Replay

Use an explicitly source-consistent build of the six changed production files;
rebuild their complete source-reverse closure in that build. Preserve all Lean
facets, including `.olean.private`, `.olean.server` and `.ir`. The independent
integration owner performs the product-wide join; do not overlay only `.olean`
files on an incompatible parent.

Run the small actual public-check diagnostic with supplied fixture locations:

```sh
python3 replay.py --lean /SDK/bin/lean --imports /COHERENT/lib/lean \
  --cli-imports /CLI/lib/lean --cases /FIXTURES/cases.json --out /RESULTS
```

Each case supplies `label`, `source`, `target`, `operand` and
`expected_accept`; optional SHA256 fields are verified. Relative paths resolve
against the cases file. `operand` contains the exact counted request bytes.
The runner captures only an allowlisted environment and kills its process group
on timeout. No fixture binary, SDK, native product or private temporary path is
required by the replay script. Historical paths inside the receipt identify
original executions and are not reconstruction dependencies.
