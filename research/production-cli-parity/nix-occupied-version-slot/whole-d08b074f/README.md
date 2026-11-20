# Whole-suite comparison: d08b074f versus 2e1

The exact central frozen `d08b074f4215fade2aac7170cfb4334980a8b6e3` executable passed the same official/local suite envelope and augmented controls as 2e1. **No enrolled result differs**, including supplemental emitted-file digests. This is a finite regression result, not whole source equivalence or unrestricted ELF/loader correctness.

| Check | d08 result | Difference from 2e1 |
|---|---|---|
| upstream scripts, including direct invalid-ELF check | 65 pass / 0 fail / 9 skip | none per script |
| original local scripts | 80 pass / 0 fail / 1 skip | none per script |
| rewrite property, seed 20261119 | 25 pass / 0 fail / 6 skipped, 31 attempts | none; complete log equal after fresh workdir normalization |
| ABI malformed/empty/endian matrix | all recorded statuses/observations | none |
| compound commands | status, stdout, stderr, target SHA, changed-byte count | none |
| ARM/s390x raw-byte and APT guest checks | all recorded statuses/observations | none |

The source/executable hashes, root build receipt and full observations are in `summary.json` and hash-bound `results.json.gz`. The binary SHA256 is `892e8a4672c21fc27e049203328926bb3134aa04416a983b805d928ac444fcc7`. The completed suite receipt SHA256 is `9a06987a1ce510594e807ad954928087ee78d77dac700a4b3d3c07075d5b640c`.

The replay owner used only root's central frozen product after its atomic binding receipt became available: 21 fresh modules, 96 inherited, 117 setups and 7,083 compiler bindings. HEAD, binary digest and binding source/native fields were independently checked. This packet performed no native build and does not recast that source-reverse build as an independent cold build. Unavailable facet distinctions remain in the original root receipt.

All 81 local case scripts are byte-identical to the 2e1 run and to their archived exact Git source. Official script/tool/initial-fixture digests match the established envelope. Source changes relative to 2e1 are confined to three production Lean files (53 insertions, 14 deletions); no suite expectation was changed.

## Omissions

Unchanged upstream skips: `verdef-relocate`, `set-rpath-rel-map`, `remove-rld-map-rel`, `large-page-dynamic`, `executable-header-rewrite`, `executable-page-growth`, `header-load-pht-growth`, `short-first-segment`, `strip-gap-rewrite`. The unchanged local skip is `version-section-references`. Six property attempts were skipped as recorded by the original harness. Skips are not passes.

Root separately owns the new cache, loaded-byte, provider and reference direct comparisons on this joint binary. They were not rerun or counted here. No claim follows about those new cases from this existing suite. The supplemental corpus includes deliberate refusals and validation errors; equality means the complete recorded outcomes match 2e1.

## Recheck the comparison

`compare.py OLD_RECEIPT NEW_RECEIPT` compares every enrolled field, including target hashes, and prints the exact differences. Both receipts are embedded in `results.json.gz` under `baseline-2e1-receipt` and `receipt.json`. It omits only changing source/executable identities and raw log digests from semantic comparison. The complete property log was independently compared after normalizing its fresh temporary work directory.

The archive also preserves the actual launcher and suite/collector sources, all logs, initial input-scope hashes and the root compiler receipt. The recorded launcher invocation used a fresh `jointcachemoded08` run key with the exact central source and binary hashes; no other owner ran this whole suite. Re-execution requires the pinned tool/guest/fixture envelope referenced by the original receipts. These receipts do not bundle or rebuild that environment.
