# Reopening i386 relocations after a positive file insertion

On the upstream `no-rpath-i386` executable, the selected i386 relocation reader observes one 8-byte DT_REL record and three JMPREL records totaling 24 bytes. Both the main executable and the glibc-opened object roles select these records. None has type R_386_RELATIVE, so the implicit addend array is empty in each table. Changing either table's first offset byte changes the retained observation.

## Source theorem

`Model.enroll` and `Model.geometry` start with the original bytes, a sparse field assignment, the cut and advance, and a single moved payload. Projected scalar values come from the original bytes and assignments. The source qualifier reconstructs the ELF header, program and section rows through the existing class-indexed reader on those small record windows. It proves the actual fresh `view` using `Fields.Columns.view_columns`. It elects 4096-byte LOAD layers and both PHT origins through the production address selectors. This profile requires both elected origins to coincide with the nominal PHT and exactly one PT_DYNAMIC.

`Model.active` proves the actual reopened active DYNAMIC rows from the source-assigned fields, including the terminator. The same geometry and active-row evidence feeds two consumers. `Model.mappedPath` proves freshly resolved strings at the elected PHT using the relocated pool payload. `Model.relocations` proves `retainRuntimeRelocations p.src p.out = .ok ()`. It obtains relocation coordinates from the projected active rows, interprets the two source-supported table windows, and compares their records and alignment with the original production reader. The normal entered byte constructor is `p.out = installMoves (emit p.src p.ws) p.cut p.advance #[p.move]`. No qualifier runs a reader on those future bytes. The existing scalar column decoder handles the physical splice; production `runtimeBytes`, `observeRelocationRows`, and `relocationViews` supply the reopened meaning.

The sufficient profile requires Linux i386, file-backed single-origin windows and valid source-assigned table geometry. It covers two nonempty, complete REL-form tables and an empty list of implicit relative sites. It conservatively declines alternate PHT origins. Different supported origins, implicit sites, RELA and RELR require additional cases. The source-valued field schedule is a realization resource. A general proof that the complete ordinary writer selects that schedule, including the moved static section symbol, remains open.

## Concrete admission and counterexamples

`SourceCases.lean` supplies fixture-specific original field locations. The positive qualifier does not inspect the output file. Only after it succeeds does the driver call the actual `setClassPath` on the OSABI-staged input and independently compare the entire result with the constructed bytes. This identifies the plan with that ordinary lower writer on the two literal inputs. The adjacent higher-level grouped command evidence covers argv parsing and publication.

* Guest ABI byte 7 changes from 0 to 3. Both modes select PHT file offset 52 and PT_DYNAMIC address 0x8049544, extent 240. Both read the requested `$ORIGIN/libs`.
* Initial and final table bytes are identical at file intervals [664,672) and [672,696). The new pool occupies [1336,1423), the file advances 4096 bytes, and the old [1348,1588) DYNAMIC table reopens at [5444,5684).
* Adding a single conflicting assignment at 664 or 672 to the source plan declines the source qualifier in both modes. Independently modifying that byte on the actual completed file makes the ordinary relocation guard return `path edit changes runtime relocations`, although both arrays of implicit sites remain empty.
* An additional final LOAD mapping the first page to the same physical origin preserves both selectors at 52 and passes the geometry qualifier. Moving its backing by 4096 moves both actual origins to 4148. The same qualifier declines before any target read. These two altered PHTs are geometry tests, outside the ordinary setter's claimed outputs.

Original SHA-256 is `abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70`. Both 11,424-byte files match the adjacent grouped writer's byte hashes, default `729a1f08296ef9ae6f1f48b9b115dbc6641b622affc85848f27353cce131d466` and forced `c90d0bbb3d85c95c5e26328109872a954f3d65aaa289ea9a18d1e260559ff787`. The finite equivalence check and the universal conditional readback theorem are distinct.

## Replay

Use `python3 replay.py --sdk /path/to/lean-4.29.1/bin --lib /exact/391/build/lean --repo /path/to/patchelf-lean-rebased`. This compiles only research leaves, checks both public proof roots with leanchecker, reruns both controls, compares every opened product and research source/facet/import with the ledger, and removes its temporary directory. The exact product is 39196b7d. The grouped dispatch candidate changes Flags, outside the proof's lower product cone.

The actual measured dependency cones are 27 modules / 4,419 physical / 3,933 nonblank lines for relocation retention and 22 / 4,042 / 3,588 for mapped path readback. The union is 28 / 4,458 / 3,970. Including the literal fixture driver and its actual class setter gives 73 / 20,561 / 18,437. The production source delta is zero. InstallReader and RowDecoder are taken from the shared append-row source at `4c4ae8dee`. The ledger counts shared modules once.
