# Published path bytes and section-selected NEEDED at caad499

The new print observer reads named sections. Package search and relocation retention have distinct consumers that follow runtime declarations. On an AArch64 executable, changing only the file locations of the two selected sections and one dependency spelling inside their copied pool left the original PT_DYNAMIC/DT_STRTAB bytes intact. The selected Lean command and upstream C printed the exact non-UTF-8 name from the copied section. The preceding 7542460 did too. Natural alignment distinguishes the new reader on the same file. [Source-level distinctions](SectionRead.lean) · [exact input, output, stderr and binary hashes](print-observations.json)

| Source or invocation | caad499 | Pinned upstream C |
| --- | --- | --- |
| Unaligned file-backed named DYNAMIC, print only | Refuses alignment | Refuses alignment |
| Unaligned named DYNAMIC with SHT_NOBITS, print only | Succeeds with no names | Refuses alignment |
| Aligned section with a bad sh_link, print only | Refuses inconsistent link | Prints names from the named pool |
| Aligned split pool, set path and print, either argv order | Refuses relocation retention before printing | Succeeds and prints section names |
| Aligned split pool, replace NEEDED and print | Prints then refuses section selection, no output file | Prints and publishes |
| Ordinary input, replace NEEDED and print | Prints original list, reopened file prints replacement | Same |

Upstream printNeededLibs selects both sections by name, resolves strings against the selected string table and reads the typed Elf_Dyn span. The generic typed-span accessor enforces natural alignment. The Lean flag interpreter passes true to View.dynamicStrings; its NOBITS return precedes the alignment test and its nonempty interpretation checks the numeric link. [Upstream printNeededLibs](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2196-L2213) · [upstream typed-span alignment](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L631-L644) · [executable Lean cases](SectionRead.lean)

The NOBITS and sh_link cases distinguish upstream behavior on structurally disputed inputs. They do not establish the applicability of the path theorem on those files. The generator edits a copy of the AArch64 system true and checks all source hashes after use. It runs five invocations on five sources with three binaries. The first trial incorrectly assumed a single NEEDED row. The final generator elects the entry whose original name is libc.so.6 and checks both dependency names. [Generator and assertions](printed.py)

## Certified source and reached publication

The 72 proof sources from [754](../occupied-754/README.md) apply unchanged to the new CLI, maps, flags and ClassView definitions. The host theorem still establishes success of the zero-advance pathless insertion under its independently checked source conditions, including the returned byte interpretation and the monotone alignment guard. Its literal IO theorem specializes a single path command. Reopening a mixed-command output and printing a NEEDED list is separate measured evidence. The matching GNU proof covers the original ordered version-definition/auxiliary name interpretation and qualified cleanup. [Host compiler bindings](host-bindings.json.gz) · [GNU compiler bindings](gnu-bindings.json.gz) · [checks and counts](verified.json)

The direct class writer rejects the three extra inputs with a complete terminator but enlarged/split runtime extent. The literal CLI succeeds on each through its available dispatch. Conversely, the direct writer constructs a candidate for the dangling PLT role, which fails publication. These distinguish source resource rejection, candidate computation and final observable success. [Direct caller](DirectSlot.lean) · [direct results](direct-operator.txt) · [byte-level qualification and literal results](extra-results.json) · [six native/literal controls](native-controls.json)

For replay, build the actual caad499 production and its proof-only ByteRoundtrip facet with the pinned 4.29.1 SDK. The host driver reconstructs every research source from the preceding two archives and verifies its hash before building. The print runner also takes the preceding 754 executable and the pinned upstream C executable. Temporary output directories must be new.

```sh
python3 build.py --project PROD_CAAD/lean --sdk SDK429 --out HOST_BUILD
python3 extra-controls.py --project PROD_CAAD/lean --lean SDK429/bin/lean --imports HOST_BUILD/olean --true /usr/bin/true --out BYTE_CONTROLS
python3 printed.py /usr/bin/true PREVIOUS_754 SELECTED_CAAD REFERENCE_C PRINT_CONTROLS
LEAN_PATH=PROD_CAAD/lean/.lake/build/lib/lean SDK429/bin/lean -DwarningAsError=true SectionRead.lean
```

The GNU source-reverse verifier takes the preceding occupied-754 GNU build as its parent. An initial post-build receipt check looked for paths relative to the lean subdirectory and saw an empty change list. The final verifier checks all four source paths from the repository root and independently rebuilt the affected cohort before running native controls. [Verifier](gnu-build.py) · [GNU outcomes](gnu-results.json)
