# Shared program schema experiment

Private implementation **b922e39f** changes the actual normal encoder's PHT row writer to consume `ClassView.Format.program`, the same field declaration as the class reader. Its unconditional `programWrite_eq` proves exact legacy bytes, including natural-word truncation. The old writer remains as compatibility reference; no production retirement is claimed. Parent is frozen f233c0b6 / Lean4.29.1.

The full default build passes201 jobs after five ByteRoundtrip unfolding adapters. Independent actual compiler-binding review checks101 default modules:21fresh and80 source-identical parent artifacts,5376 project facet bindings. The initial static inventory omitted the umbrella and included a non-default test; final review uses actual compiler setups and records the correction. This is a warm source-reverse build, not an independent cold build.

The generic executable inverse proves actual field reading of the same4/8-byte schema, for both endians, arbitrary prefix/suffix, first matching label and absent-field zero. `SharedEmittedProgram.emitted_program_field` consumes it on actual `encodeBody` bytes under source splice separation. All486 owned declarations in the runtime/proof/modified-module joint audit use standard axioms only. Four-format component controls pass108 checks. Production remains ELF64 little endian; component coverage does not extend production applicability.

Twelve paired normal commands (two exact real apt sources, two path modes, three requests including present-empty) match baseline exit, stdout, stderr and emitted hashes; refusal preserves sentinels and all inputs remain unchanged. These are finite observations, with no target ELF execution. The portable runner repeats those exact requests with caller-supplied binaries and source files.

The runtime Main cone grows from88/25907/23209 to89/25937/23236 modules/physical/nonblank (+30/+27 lines). Whole tracked Lean grows31/28. Generic codec+schema proof134/128, emitted adapter24/23 and reused source-overlay leaves136/128 are charged separately. Audit/diagnostic/support files and failed drafts are also included. No whole concision recommendation follows; the generic inverse is broader and larger than the prior narrow scalar codec. The sealed367-line predecessor remains a different partial contract.

The separate semantic obligation is observable: changing only the actual header's phnum to0 leaves physical PHT bytes unchanged yet fresh DYNAMIC discovery fails. This intentionally invalid mutation is a codec-sufficiency discriminator, not an ABI-valid counterexample. A duplicate-covering-LOAD control in the predecessor separately distinguishes pool section coordinates from unique runtime backing. Own-header/count/stride coherence and unique role/backing selection still require source-qualified joins.

The first raw-body/public equality assertion failed: the actual normal command restores a source trailer. The final diagnostic establishes `FileTrailer.restore` of the200144-byte encoded body equals the200145-byte public result. No universal flag-pipeline/source-common theorem is claimed.

## Reproduction

Apply implementation.patch to a clean f233c0b6 checkout and run the existing default `lake build` with Lean4.29.1. Against that source-consistent build, compile the supplied flat sources in this order with its `lake env lean`, `LEAN_PATH` set to the supplied source directory, `--root` set there, `-DwarningAsError=true`, and `-o NAME.olean`:

1. SharedProgramCodec, SharedSchemaLaw.
2. SyncLayout, ActualEncodedPHT, SharedEmittedProgram.
3. AuditFinal; run FormatControls with `--run`.

For exact normal command replay:

```sh
python3 replay-portable.py --baseline OLD --candidate NEW \
  --original ORIGINAL_APT --renamed RENAMED_APT --output FRESH_DIRECTORY
```

The runner pins the baseline binary hash. Exact input hashes, requests, argv, output/error hashes, compiler/facet bindings and SDK hash are in the compressed reports and `report.json`. `attempts.tar.gz` retains failed builds/proofs and final successful logs; private paths there are historical provenance, not portable defaults. `review-bindings.py` and `seal.py` preserve original review logic and private workspace provenance; they are not portable cold builders.
