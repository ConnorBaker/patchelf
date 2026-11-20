# Actual VERNEED count and ranked-link producer fact

`CompactNeed.compactRow_verneed` derives success of **actual production `ResolutionCache.compactRow`**, preservation of its original `sh_info` value, and the ranked numeric `sh_link`. It is not a new row writer. The unchanged production source is exactly f8fa943310f877a8752c96dbe7a520b27d9ce32e.

On a genuine removed ordinal `0 < n < sections.size`, `countCoherent_iff` reduces the actual writer's two Boolean conditions to the direct ORIGINAL eligibility predicate:

`(readU64 row 8 &&& 0x40 = 0) ∨ (readU32 row 44).toNat < n`.

Thus a VERNEED count that is simultaneously declared as a section index must remain below the removed ordinal; zero is included. This is compatibility of two retained interpretations, not a universal ELF-validity rule. No target/compactRow/check success is a source premise. The 48-byte source row bound covers both actual word reads. The surviving link must differ from the removed index.

`compactRow_verneed_referent` further proves that the adjusted link selects the same original Array section occurrence after `eraseIdx`. Its optional equality deliberately permits None/None at invalid links. **Successful linked VERNEED interpretation separately requires an elected, in-bounds SHT_STRTAB.** The law does not substitute numeric rank for that binding.

The result observes scalar VALUES, imposes no extra region-disjointness rule, and so does not exclude equal-value overlaps. It does not establish the byte license of the whole eventual assignment schedule. In particular, bulk `LayoutPhases.sectionRows` membership, subsequent symbol-row writes, and the final whole-file/root frame remain unproved here; no successful normal command is inferred from this row law.

## Existing API and cost

The proof consumes production `compactRow`, existing Splice reader laws, existing ByteLevel `readU32_writeU32`, and core UInt32 subtraction bounds. The five-line Array adapter uses core `Array.getElem?_eraseIdx_of_lt/_of_ge`; this duplicates the existing `CacheRoles.erased_reference` proof shape in source-validity/source/IndexBindings. In the integrated public caller, where IndexBindings is already imported, use that existing theorem directly. The isolated version avoids pulling PathSymbolNames through IndexBindings solely for this low-level result; this is an explicit source/import tradeoff, not a claimed library retirement.

Measured actual product-only closure:26 modules /14,534 physical /13,035 nonblank. Adding CompactNeed gives27 /14,612 physical; nonblank is in receipt.json. Proof source78 lines; separate source-certificate/actual-writer control23 lines. Existing executable code is unchanged and nothing is retired. No 127-module linked-reader or full public/native build was repeated.

All26 selected product sources and registered compiler facets were freshly restored and checked by the existing recovery route. CompactNeed and Controls compiled strictly on Lean4.29.1. `leanchecker CompactNeed` passed; root independently checked exact source2f95dcb5 and artifact66645b12. Theorems use standard three axioms. The initial reused recovery controller's obsolete final ErasedVersionSections checker failed after the smaller selected build completed; the replay below corrects its target to actual ResolutionCache. A UInt32 numeral normalization and unused simp warning were repaired before final acceptance.

## Actual matched controls

These extend the original count-reference generator153ae3e3, retaining its immutable input blob/hash.

- clear count39: source certificate true; actual compactRow accepted; count39→39, link4→4.
- flagged count39: source certificate false; actual compactRow accepted; count39→38, link4→4. Existing sourceReady acceptance does not imply retained-count preservation.
- wrong-kind numeric link: source certificate true; actual count39→39. This intentionally illustrates that the numeric law does not prove a valid STRTAB election or reader success.
- ranked STRTAB: redirect the original numeric link to existing final SHT_STRTAB42; source certificate true, actual count39→39 and link42→41 after removing38.

Controls return a source-derived PLift certificate of the actual row theorem, then independently run compactRow. No target-shaped checker defines eligibility. There is no native-loader claim for these metadata mutants.

## Replay

`python3 replay.py --repo <rebased checkout retaining frozen Git inputs> --sdk <Lean4.29.1 SDK>`

One TemporaryDirectory restores the26-module product subset from the archived content-checked routes, compiles the proof/control, checks the kernel, regenerates the four actual originals, and removes itself on completion or failure. The packaged controller was syntax-checked; this record's build/control logs come from the same actual26-module run, not an additional full replay. No environment dumps or binary fixtures are archived here.

The [header-selection theorem](header-selection/README.md) now derives the actual emitted table span, exact decremented count and 64-byte stride. It consumes the same cache assignment run as the writer. A byte-identical copy of the section table at a different address preserves all decoded records on both fixtures while changing the header's chosen location. Requiring the eight offset bytes to retain their value is a sufficient condition for this placement.
