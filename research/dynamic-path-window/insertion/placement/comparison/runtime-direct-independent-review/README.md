# Incremental runtime removal / direct activation review

All sixteen necessary additive leaves independently compiled warning-free with the default 200,000 heartbeats. Their 237 owned declarations use only standard axioms. All 5,423 original available project bindings match the final selection, and six joint import groups pass. The previous verified332 selection remains unchanged; this is not a 348-module cold rebuild. Exact sources/artifacts, original records and audit logs are retained here.

## Actual contracts

`RuntimeRemovalProof.remove_useful` uses successful **source** header/PHT/runtime DYNAMIC/pool/entry reads, a unique PT_DYNAMIC and independently stated `Resources`. The latter states one final live path, all earlier rows pathless/nonzero, source capacity/fit and separation of the eight-byte path tag from header, PHT and pool. No target/check/WP premise is present. `remove` itself performs those source reads and checks. `RuntimePathMeaning.meaning_useful` proves actual public computation success and the actual runtime interpretation equals `DirectSpecification.pathMeaning none` of the source interpretation. This is runtime entry meaning, not full ELF/loader meaning.

The runtime implementation writes DT_NULL at the final live path tag and retains its value, the old pool and all bytes outside that tag. It does not need a section table or static symbols, does not shrink extents, and does not scrub obsolete path text. It still requires a sole trailing path; already-absent, earlier or multiple paths are not generalized CLI no-ops. Its meaning/retention contract does not include optional GOT, full target Boundary, hashes, version identities, native lookup or Nix dependency cleanup. The previous review's GOT/tag alias remains relevant; narrowing dependencies does not establish that additional retention.

`DirectSlot.Available` independently names pathless source rows, two actual source NULL rows, capacity in BOTH source PT/SHT views, a residual value referring to the requested actual source CString, actual source optional-GOT observation, and source observation-range clearance. `DirectSlot.useful` proves the actual checked candidate succeeds. `DirectSlot.realizes` additionally proves the actual runtime entries append the path, the target's own header/SHT selection and numeric linked-pool resolution lead to the same ordered section rows, and the elected source byte ranges are retained. It does not take a target parser or expected target image as a source condition.

`DirectSlot.projected` connects that append to the existing Some meaning through `PathOrderProjection.observe`. This is a deliberate scoped observation: it preserves order/multiplicity within paths and nonpaths but forgets their interleaving, including the previously compiled POSFLAG/NEEDED adjacency counterexample. It is not the old full ordered Some Effect. The full-boundary source prerequisite remains on this direct operation, so sectionless support belongs to runtime-only None, not direct activation.

`DirectSlotWitness.certify` (4b78d314…) returns a PLift carrying the actual projected useful-success theorem. It builds `Available` from attached source reads and actual checked propositions, without constructing a target to decide admission. These literal witnesses were independently exercised on pristine true with Some-empty, and on the removed provider file with its nonempty residual path. Availability is intentionally limited by the source residual CString; this is not arbitrary new-text allocation.

## Finite adversarial replay

All seventeen final controls pass (`portable-replay.json`), with exact diagnostics, output bytes and unchanged input hashes:

- Pristine `/usr/bin/true` SHA a82c1b5f… obtains a literal source witness, and actual direct Some-empty produces d9a6093d…. Actual public low None restores the exact pristine SHA. A separate full runtime-payload replay agrees.
- The previously removed provider file 1ba398e0… obtains a literal nonempty source witness; actual direct activation of RPATH `$ORIGIN/first` reconstructs exact 1a9f0336…. No native execution was performed by this review.
- Zeroing section-table metadata on the actual pristine activation produces a new sectionless source. Its literal source `Resources` decides true, actual low public None succeeds, and the full runtime ordered-payload replay agrees. The independently pinned sectionless 9a19c1ab… also succeeds and emits exact 10839578…. Neither test supplies target metadata to the reader.
- A source SHT_DYNAMIC shortened to include only the original first NULL is refused by the checked candidate (`both DYNAMIC views need a following slot`) and by the literal witness (`insufficient source SHT_DYNAMIC capacity`). This addresses the earlier unsafe reactivation counterexample without claiming all layout policies need that capacity.
- A source DT_PLTGOT pointing at the candidate tag is refused by both the candidate and literal witness, with their exact source-clearance diagnostics. No output is written on either refusal.

All fixtures are little-endian AArch64 under the actual reader profile. No big-endian finite replay, native ABI validity or loader equivalence is inferred.

## Costs and limitations

Generated source-cone counts include every imported project source, proof, adapter and CLI. They exclude external Lean/mathlib sources. The complete selected additions are **889 physical / 831 nonblank** lines across sixteen files, with **zero production retirement**. They are additional coverage, not a net-concision result.

| Endpoint | Modules | Physical lines | Contains DirectBoundary |
|---|---:|---:|---|
| Low public RemovePathMain | 37 | 4,743 | No |
| Low requested-meaning theorem | 46 | 5,929 | No |
| Direct executable Main | 97 | 12,085 | Yes |
| Direct projected source witness | 151 | 17,405 | Yes |

The low reader therefore really removes the full Boundary dependency; the direct proof still carries it. `source-costs.json` contains exact closure membership and source hashes, rather than inferring costs from directory membership.

## Portable reproduction

Use the separately published low primary bundle (manifest 414d0f64…), guarded-slot package (commit 8d94e72…), and frozen DirectSlotWitness4b78d314… source. First use `assemble.py` with explicit `--low-sources`, `--direct-sources`, `--witness`, `--imports`, and a fresh `--out`. It checks all 348 artifact fingerprints and all sixteen exact source hashes, then assembles the selected source leaves. It does not rebuild the proof world. Each producer package supplies its own incremental build; original records here establish this independent selection.

Then run:

```sh
python3 replay.py --imports /path/to/verified/olean --sources /path/to/assembled/sources \
  --lake /path/to/pinned/lake --mathlib /path/to/pinned/mathlib \
  --pristine /path/to/pinned/true --provider-removed /path/to/lean-after \
  --sectionless /path/to/pinned/sectionless.elf --out /path/to/new/output
```

Every input SHA and requested mode/text is checked; generated files and outputs have separate directories. Successful bytes and refusal diagnostics are compared exactly. The pinned toolchain/mathlib are recorded in `toolchain.json`.

The first replay harness supplied no output argument for refusal cases, so it reached CLI arity rejection instead of the intended SHT check. The original runner/report are preserved under `replay-attempt1*`; `harness-correction.json` records F9. The corrected runner passed all seventeen cases in a new output directory; no admission policy, source or expected diagnostic changed. A separate message initially inferred RuntimeEntryMeaning was missing; direct manifest/artifact inspection refuted that inference before any extra build. It was already canonical313 and was reused unchanged.
