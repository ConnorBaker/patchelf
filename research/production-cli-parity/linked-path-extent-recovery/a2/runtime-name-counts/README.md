# AArch64 runtime sources for symbol-name acquisition

The per-page reader uses the caller's elected PT_DYNAMIC and page layers. It returns independent SysV declared nchain, SysV chain reach, GNU chain reach, and bounds covering the named symbol ordinals in main and PLT RELA. Reaching ordinal three requires four prefix records, including ordinal zero. These prefixes can include symbols no lookup requests. The containing common-name observer separately elects section declarations and a mapped symbol table and interprets its names. This component computes acquisition bounds. It does not preserve hash lookup order, symbol binding, relocation values or whole loader behavior.

[The source change](../../../../../lean/Patchelf/Elf/RuntimeNameCounts.lean) adds 60 physical product lines over 31d2218a. The generic GNU acquisition uses an 8-byte ELF64 bloom word and the existing 4-byte bucket/chain words. The existing relocation-row reader checks coordinates, bounded extents and stride, then passes original bytes to the acquisition without reading any i386 relocation operand. AArch64 RELA is 24 bytes with r_info at +8, upper 32 bits selecting the symbol. Ordinal zero and NONE, LP64 NONE, RELATIVE and IRELATIVE contribute no external name; other positive ordinals are included conservatively. REL and Android packed REL/RELA are excluded. RELR rows contain no symbol ordinal. These are initial symbol-name demands, distinct from possible version reads in glibc's relocation phases.

| Independently built image | SysV declared / reached | GNU reached | Main / PLT RELA | Native consumer |
| --- | --- | --- | --- | --- |
| GNU-only exported functions | absent | 4 | 0 / 0 | dlsym(export42) returns a function producing 42 |
| GNU-only imports, no own exports | absent | 0 | 4 / 3 | constructor loads payload 13 and passes it through a PLT call, producing 42 |
| GNU-only local function | absent | 0 | 0 / 0 | dlsym(local42) reports absence |
| SysV-only with deliberately shortened nchain | 1 / 4 | absent | 0 / 0 | dlsym(export42) still yields 42 |

The first three are tested with GNU-only and dual GNU+SysV hashes, and with the actual SHT_DYNSYM intact, reduced to zero extent, or changed to SHT_PROGBITS. Removing the entire section table gives six further native successes, but the existing containing ClassView.view reader declines those files. A one-byte later LOAD independently switches the operative GNU bloom and buckets while the nominal GNU hash is empty. Under 4 KiB native Linux the original mapping misses and the shadow mapping finds export42. Moving the later byte across the 4 KiB boundary produces an actual miss with a modeled hit at 8–64 KiB. All LOADs are congruent modulo 64 KiB. Every page observation is recorded rather than assuming p_align is the mapping granule. Native local package apt separately returned GNU bound zero, main RELA 55, PLT RELA 54 at every modeled page size.

[The replay](replay.py) generates the DSOs from C with GNU ld and runs 28 fresh processes, along with 110 program/page observations and six sectionless-reader refusals. [Results](result.json) include every original input digest and all observed bounds. Run on AArch64 glibc with a 4 KiB page and the source-bound Lean 4.29.1 library. Use a new working directory.

```sh
python3 replay.py --lean "$SDK/bin/lean" --imports "$PROJECT_ARTIFACTS" \
  --cli-imports "$CLI_IMPORTS" --work "$NEW_DIRECTORY"
python3 historical.py --repo "$REPO" --output "$NEW_DIRECTORY/Historical.lean"
LEAN_PATH="$PROJECT_ARTIFACTS:$CLI_IMPORTS" "$SDK/bin/lean" -DwarningAsError=true "$NEW_DIRECTORY/Historical.lean"
```

[Laws.lean](Laws.lean) computes the actual zero-record and singleton RELA reader for arbitrary input bytes and byte order. [The two all-input equalities](historical.log) compile by reflexivity against the historical source implementations, preserving the prior GNU 32-bit reader and the earlier relocation callback with its operand reads. The sources are extracted from the immutable Git object by the runner. [The build receipt](source.json) identifies five newly compiled modules. Only compiled source-level execution is claimed for this component. The native comparisons exercise the platform loader's observations of the test DSOs.

[HashFrame.lean](HashFrame.lean) also gives all-result congruence for the exact SysV and GNU traversals. Sufficient SysV resources cover the bucket-head block and possible bounded chain words; the GNU alternative covers selected header, bloom, heads, bounded chain words and possible acquired suffixes. This stronger sufficient resource can include unvisited bytes. The separate outer counts_congr theorem accepts equality just for the elected actual hash results and selected relocation record projections. This permits a source trace of the successful reads to establish the same result when checking all possible suffixes would be expensive. A changed DYNAMIC table outside those supports is compatible with the theorem. All three declarations compiled with maximum 200,000 heartbeats and standard kernel axioms. This is a component of a source-qualified caller, with the consuming producer responsible for its mapped read resources.
