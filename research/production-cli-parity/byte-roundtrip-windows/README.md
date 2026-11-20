# Shared readback windows in the existing encoder

Against production `744d274a`, the same `ByteRoundtrip` public interface compiles
with 119 fewer physical / 122 fewer nonblank lines: 2,810/2,656 becomes
2,691/2,534. All three new private proof helpers are included. No encoder, reader,
write order, executable definition, import, public theorem statement or source
qualification changes. This is a proof-source reduction, not a new ELF adequacy,
upstream parity or whole-port concision result.

The actual encoder first splices the header, PHDRs and SHDRs, then folds ordered
section writes over that prefix. Existing
`Encoder.readU8_foldl_section_splice_preserved` already supplies the latter frame.
The new private `readU8_encode_before_sections` discharges its common section-fit
facts once for arbitrary fitting disjoint source windows. The three existing
header/PHDR/SHDR readback theorems consume it, retaining their original disjointness
and normalization assumptions. Their remaining ordered splice steps still use the
existing splice simproc. There is no assignment mirror or alternate renderer.

A second small law lifts actual `Reader.readU8` equality on a fitting window to
`ByteArray.extract` equality. The existing header, PHDR, SHDR and section-content
extract theorems all consume it. A shared normalized-size fact supplies their
bounds. The previous region-specific getElem theorems remain public and unchanged;
they are no longer needed to repeat the extract extensionality argument.

The full changed module compiles warning-free on the pinned Lean 4.29.1. The
compiler reports the same 122 public declaration types after removing irrelevant
binder names/metadata, with no addition, omission or type difference. All owned
module declarations use only the three standard axioms (262 before, 259 after;
generated proof auxiliaries explain why this differs from handwritten helpers).

All 20 source-reverse callers were rebuilt from the established consistent 744d
parent, after removing their inherited facets. This includes six production
proof/library clients and fourteen interpreter research clients. The unchanged
`TinyInterpreter.command`, concrete `canonicalDomain`, and emitted-file
`kernelRequested` all compile together; all 665 declarations owned by the 21 fresh
modules pass the standard-axiom audit. This is a warm source-reverse verification,
not an independent cold parent build. It introduces no native executable or suite
result and does not broaden the interpreter's existing source profile.

Compiler `--deps` gives the matched public-interpreter source cone as 112 modules,
30,465/27,421 before and 30,346/27,299 after. The full rebuilt library plus
interpreter union is 121 modules, 33,147/29,858 before and 33,028/29,736 after.
No adapter outside the changed module is required. Audit, census and historical
local rebuild scripts are separate evidence/support, not production retirement.
The older GrowEOF interval-reflection note inspected these origins but took a
different fallback; the rejected program-schema experiment changes a codec and is
not reused or credited here.

[Receipt](receipt.json) binds [the evidence archive](evidence.tar.gz), all frozen
source snapshots, compiler invocations, direct imported-artifact hashes, public
compiler type inventories, strict logs and audits. The archive preserves the
initial import-root failure and unsealed window-only exploration; only the final
frozen combined compilation and its complete reverse closure are accepted.

For reproduction, use the exact 744d production and published interpreter-source
parent, the pinned 4.29.1 SDK and its matching Cli build. Extract the source
snapshots into a private tree. Copy the established consistent parent artifacts,
remove every facet for the 21 modules listed in `reverse-plan.json`, and compile
those source snapshots in dependency order with `-DwarningAsError=true`, starting
with `Patchelf.Elf.ByteRoundtrip`. Include all unaffected interpreter artifacts in
the same curated import root. Run `Audit.lean` separately against each old/new
module to compare its JSON type inventory, and `AuditAll.lean` against the rebuilt
closure. The archived `rebuild.py` and command records are the exact local run,
with historical absolute parent paths; they are not advertised as a turnkey
portable runner. No C/native rebuild, ELF execution or full suite is needed for
this proof-only comparison.

## Combined source rebind

The separate [joint receipt](joint-receipt.json) rechecks the actual
`5bcfa3e0` candidate, whose frozen native build and 5,430 original compilation
bindings are owned/verified separately. This work did not build another native
executable. All twenty original interpreter research sources were recompiled
unchanged against that exact production artifact parent, with all 354 owned
declarations standard-only. Its actual `ByteRoundtrip` has the same 122 public
types and 259 standard-owned declarations. The public command, concrete source
witness and own-file kernel interpreter theorem all pass together.

The actual compiler source cones are now 112/30,265/27,218 for the public
interpreter and 121/32,947/29,655 for the full library/interpreter union. Against
the matched 744d cones this is −200 physical / −203 nonblank: −119/−122 from this
`ByteRoundtrip` change and a separately owned −81/−81 from the other combined
change. These are scoped source-union counts, not whole-repository retirement.
The six stronger normal-flag/native-file proof modules were subsequently built
by the interpreter owner on this same coherent inner cut; their receipt is
separate and they are excluded from these twenty-module/census counts.
[Joint source snapshots, bindings and logs](joint-evidence.tar.gz).
