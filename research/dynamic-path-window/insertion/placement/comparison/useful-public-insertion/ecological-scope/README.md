# Fixed installed-input scope check

Four installed AArch64 system files reached the current source-role election and failed with `unique SYMTAB missing`. Two installed Nix files timed out after 60 seconds each, with no surfaced admission error. None produced a complete `Useful` witness or output in this experiment. These six fixed roles establish neither a port-wide success rate nor that the timed-out inputs are inadmissible.

| Preselected role | Input | Source path | First observed result |
| --- | --- | --- | --- |
| Minimal system executable | `/usr/bin/true` | absent | `unique SYMTAB missing` |
| General system utility | `/usr/bin/ls` | absent | `unique SYMTAB missing` |
| System runtime loader | `/lib/ld-linux-aarch64.so.1` | absent | `unique SYMTAB missing` |
| System C library | `/lib/aarch64-linux-gnu/libc.so.6` | absent | `unique SYMTAB missing` |
| Nix package-manager ELF | installed `nix-pgo` exec target | RUNPATH present | timeout; stage unknown |
| Its first NEEDED utility DSO | installed `libnixutil.so.2.36.0` | RUNPATH present | timeout; stage unknown |

“Source path” means an existing DT_RPATH/DT_RUNPATH entry. Every request was **runpath `xxxxxxxx`**, bytes `7878787878787878`. [sample.json](sample.json) pins every input hash, resolved path, size and the selection rule fixed before executing the qualifier. The installed Nix wrapper was inspected as text to find its actual ELF exec target; its first NEEDED and RUNPATH selected the DSO. No wrapper, source ELF or output ELF was executed natively. Original hashes were unchanged after every case; no guards or Lean sources changed.

## Exact reached code and limits

The immutable independently verified 313 driver is `UsefulWitnessMain`, source SHA `bf189c42f73c82258b65bfe58413033ef2688f2feb1c1288672f15536a899205`. Lines 5–15 first call actual `DirectBoundary.readBoundary`, elect RX/RW/RELRO/DYNAMIC, then call `PathWindowEdit.qualifiedSites`. That function calls `staticSymbols` (line 47); lines 7–9 require exactly one SHT_SYMTAB, kind 2, or throw the observed error. Its frozen source hash and exact expression are in [report.json](report.json).

Thus the four errors occur **before** `sourcePlacement?` (driver 17), `qualifyUseful` (18) or public `realize` (20). They establish failure of this executable source-role/qualification interface, not a proof that every possible instantiation of the mathematical record on these files is impossible. All four have zero SYMTAB and one DYNSYM in the independent source-byte inventory. Both Nix inputs have SYMTAB, but the timed-out execution exposes no later guard; assigning them an absent-path, static-symbol or other rejection would be unsupported. The CLI prints source errors with exit 0, so the report classifies stdout, not exit status alone.

The required full static symbol table, local `_DYNAMIC` and local section-symbol roles, and `.got` section-name election belong to the **supported contextual/realization profile**. Such static linking/debugging information can be stripped independently of runtime dynamic linking. They are not universal ELF-validity requirements. Actual runtime PT_DYNAMIC, DT_PLTGOT where present, mapped GOT/root bytes, loader writes, RELRO/protection, and externally retained observations remain distinct obligations. This check neither shows those runtime obligations preserved on stripped files nor supports simply removing the failed guard. An eligible stripped profile needs positive runtime-derived referent/protection support and migrated consumers.

## Accepted fixture provenance

The earlier accepted source `a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635` is an **engineered research fixture**, not an unchanged installed application. Exact byte reconstruction verified this chain:

1. Earlier test DSO `a0bcb8…`: historical report describes it as compiler-produced and suffix-sharing; this bounded check did not re-establish the original compiler invocation or installed-application provenance.
2. `59dbc7…`: replace the RUNPATH row by DT_BIND_NOW with zero value.
3. `d04981…`: tighten the three declared DYNAMIC extents from 480 to 416 bytes, leaving no spare declared row.
4. `a47192…`: append a relocated SHT plus a 64-byte retained allocated section and set its marker byte.

[accepted-fixture-provenance.json](accepted-fixture-provenance.json) pins the complete hashes and source evidence. Its successful four request controls remain useful regression/nonvacuity evidence for this engineered family, not ecological coverage of these six installed files.

## Reproduction

Use the source-consistent verified 313 bundle/build and the pinned Lean 4.36.0-rc2 SDK/mathlib. No new compiler build or native ELF execution is needed:

```sh
python3 check.py --bundle "$BUNDLE313" --build "$BUILD313" \
  --lake "$PINNED_LAKE" --mathlib "$PINNED_MATHLIB" --out "$NEW_RESULT_DIR"
```

The script rehashes all 313 selected sources/artifacts against the supplied manifests, checks SDK and mathlib pins, and hashes each input before and after. Obtain the exact inputs read-only on the original installation, or provide hash-identical copies named `ROLE.elf` through `--input-dir DIR`. `--role ROLE` restricts execution to already predefined roles; it does not resample. Input binaries are not redistributed. Missing/different files fail the hash check instead of silently changing the sample. Result command paths in [results.json](results.json) are historical provenance, not dependencies of this parameterized runner.

[results.json](results.json) preserves the six original runs. [portable-smokes.json](portable-smokes.json) records a corrected-runner copied-input smoke and a separate 1-second timeout-cleanup test; the latter is only a harness control, not a replacement ecological result. The first runner killed its lake parent on timeout but could leave its Lean child running; the identified own child was terminated. The corrected runner kills and reaps the whole isolated process group. [harness-incident.json](harness-incident.json) preserves that correction and the original script digest. No environment dump was captured.

This is a scope/design finding. It changes no guard, observer promise, production code or architecture acceptance.
