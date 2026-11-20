# Elect DYNAMIC before reading the version requirements

On the installed Nix executable and libnixstore, an original-file qualifier proves successful rereading of the same GNU provider and requirement values from the emitted file. For each supplied runtime role, both sides read the DYNAMIC at its program-table origin, read the pool designated by DT_STRTAB and DT_STRSZ, and traverse the version-need records in their declared order. The qualifier uses the existing `electRows` proof to recover the emitted DYNAMIC rows from original bytes and the planned singleton write. The older pool theorem takes those rows directly. [Original and emitted reader](SlotElection.lean) · [Pool and record theorem](../SlotMapped.lean)

The executable and library fitting requests each pass all ten roles selected by the original `pathNameSource`. Each main/opened-object pair uses the same program-table file offset of 64. The five page sizes range from 4 KiB to 64 KiB. The executable contributes four version-need heads and 28 total head/auxiliary records per role, and the library contributes five and 35. The probe derives the physical slot from the ordinary `exclusivePath?` on the original input. The proof fixes the original view, layers and program-table origin for each of those rereads. It ends at the emitted singleton. [CLI results](cli.expected) · [Library results](lib.expected) · [Original-source probe](InspectElection.lean)

The theorem adds 49 lines. Its complete import cone contains 30 research modules and 2,315 physical lines, and 47 product modules and 11,960 lines. The supplied-row predecessor used 15 research modules and 1,069 lines, and 45 product modules and 11,816 lines. The literal probe costs 31 research modules and 2,336 lines, and 51 product modules and 13,833 lines. The proof and runner passed strict compilation and kernel replay under Lean 4.29.1 on 9e5495de. The receipt records the three kernel axioms of the proof, the exact original source of each inherited election leaf and the artifact dependencies. [Cost](cost.json) · [Bindings](bindings.json.gz) · [Election sources](sources.json)

From the parent directory, run the following using the frozen product, the matching SDK and the two original files. The optional `--reuse` argument accepts a completed parent verifier directory. The verification recorded here reused thirteen parent leaves and kernel-checked fourteen original election artifacts after checking their sources and imported object hashes. The replay can also rebuild those research sources from the catalogue.

```sh
python3 verify.py --elected --sdk "$SDK" --product "$PRODUCT_LEAN" --out "$NEW_BUILD"
python3 elected/controls.py --sdk "$SDK" --product "$PRODUCT_LEAN" --proof "$NEW_BUILD" --cli "$NIX" --lib "$LIBNIXSTORE"
```
