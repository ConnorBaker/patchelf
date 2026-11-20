# Independent VERNEED string pools on the ordinary path command

On Linux/AArch64 the ordinary f676598b editor uses its existing original-file slot reader when the linked version-need pool differs from the runtime pool. On each source with a usable version-need link the two ordinary modes produce the entire byte array independently computed by the lower converter. Both modes refuse a self-link with “invalid section VERNEED extent or pool” and leave the pre-existing output alone. [Literal commands and emitted files](f676.json) · [Lower converter](AlternativeModes.lean)

The four input DSOs differ only in their section metadata and, on the last positive, the addition of a string table in unused bytes. The scanner asks whether the original libseccomp Nix key still occurs anywhere in the result. The native return values are from a fresh child with the same alternate provider directory for each run.

| Link selected by section 7 | f8 scanner after either edit | f676 scanner after either edit | Loaded forced RPATH / ordinary RUNPATH on both releases |
|---|---|---|---|
| Original shared pool, section 5 | absent | absent | 35/99 · 71/99 |
| Existing static string table, section 18 | present | absent | 35/99 · 71/99 |
| Independent pool at 150000 with matching version/provider names, section 20 | present | absent | 35/99 · 71/99 |
| Version-need section itself, section 7 | command refuses | command refuses | original 71/99 |

The linked names in section 18 can have a different meaning from the runtime version strings. The new section 20 preserves the actual provider and auxiliary names while varying the string-table origin. All six successful re-openings pass the actual registered checkElected and retain the version demands and relocated import selections of their respective originals. [Old commands](f8.json) · [Six target checks](roles.json) · [Lower successes and refusals](lower.json)

An additional native client resolves the load address with dladdr(answer) and reads all 87 bytes at virtual address 2629, using the same fixed original coordinate after editing. The equal text printed by the two editors conceals a byte difference on the two independent pools. The f8 forced result starts with “iders”, a zero byte, then “N/providers:/nix/store/” at that location. The f676 result starts with “$ORIGIN/providers”, then a zero byte and replacement bytes. All 26 array reads matched the corresponding physical ranges. These DSOs export the two provider-call functions. The array read is an additional client observation at a supplied virtual address. [Native source](slot_probe.py) · [Old array values](f8-slots.json) · [New array values](f676-slots.json)

The production change replaces 13 physical lines with 10 in an existing module, from 214 to 211. The two Lean probes and five Python replay files add 178 test-only lines. This comparison compiles zero new theorem modules. The f8 lower comparison consumes the prior bound slot and its conversion. It gives finite byte equality on these sources. [Source and native build fingerprints](build.json)

## Replaying

On an AArch64 Linux host with the two named editor builds, the research Nix reference scanner, the bound f8 ModePublication import directory, Lean 4.29.1, and the f676 production import directory, run

    python3 replay.py --f8 OLD_EDITOR --f676 NEW_EDITOR --scanner NIX_SCAN \
      --lean LEAN --lower-imports F8_RESEARCH_IMPORTS \
      --product-imports F676_PRODUCT_IMPORTS --work NEW_DIRECTORY

The replay includes the small compressed original and two provider DSOs. It reconstructs each changed original, including section 20, and checks its recorded full digest. It compares exact outputs and error text, scans each file, executes both functions, reads the old slot in memory, and applies the actual version-role checks. Executable digests record the provenance of this run. The replay compares all per-case evidence even if a local rebuild has a different executable digest. [Fixture reconstruction and driver](replay.py)
