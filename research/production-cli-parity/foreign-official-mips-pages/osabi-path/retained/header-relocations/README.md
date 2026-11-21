# EI_OSABI and the MIPS runtime-relocation reader

On product `39196b7d`, `OsAbiCheck.headerRelocations` acquires the original nominal PT_DYNAMIC, reads its rows through the source LOAD backing, and derives the file windows for each nonempty REL, RELA, JMPREL or RELR record table that the existing reader selects. Its source permissions allow a write that overlaps a retained window when the byte agrees. It uses the existing source-derived header-view equation and the original 32-bit MIPS interpretation. The executable `HeaderRelocationCases.original` supplies that equation from the shared `OsAbiCheck.resource` constructor on original inputs. It never reads a proposed target to decide the header qualification.

The result carries the two actual successful `relocationViews` equations with the same format, ordered tables, records and alignment flags. `HeaderRelocations.finish` consumes the staged-to-final retention supplied by the existing same-spelling `ModeCommand.pureSource` computation and proves the ordinary original-to-final `retainRuntimeRelocations` success. It covers the identity fast path when the staged bytes already equal the output. The tables here have nominal LOAD backing. The MIPS relocation reader uses the file's program-table origin and no i386 mapping world. Independently selected page worlds still belong to the path, symbol and version observers. This proof does not impose i386 relocation-site reads on MIPS.

The verified source tests set original byte 7 to 9 and request Linux OS ABI 3 with the present text `/nonexistent`. Both path modes qualify for the executable, the provider with one original 32-byte DT_REL, and the split-table executable. The grouped Main entry writes files in all six cases.

| Provider's selected DT_REL | Header resource for 9→3 | Literal Main in both modes |
| --- | --- | --- |
| Original VA 0x4b8, 32 bytes | admitted | writes |
| VA 7, 8 bytes | refuses on byte 7 | relocation diagnostic, destination sentinel preserved |
| VA 8, 8 bytes | admitted | writes |
| VA 4, 32 bytes | refuses on byte 7 | earlier dynamic-symbol-name diagnostic |
| VA 8, 32 bytes | admitted | earlier versioned-symbol-count diagnostic |

The shortest pair isolates the final relocation guard. Its original record offsets and symbol fields need no changed byte outside DT_REL/DT_RELSZ. Keeping OS ABI 9 also makes the overlapping relocation resource pass. OS ABI 9 remains outside the downstream same-spelling mode proof's dispatch profile. The crafted REL windows test the observed data and error order. No loader execution is claimed for them.

The independently compiled source leaf adds 99 physical Lean lines and two declarations concerning the actual grouped retention call. It imports the existing HeaderView, ModeRelocs and LinkedSupport proofs. The source/test harness and generator are separate. The complete production caller remains unchanged.

Run `python3 replay.py /path/to/lean /group/header/proofs:/group/mode/proofs:/group/391/lib` with the grouped source-bound Lean 4.29.1 tiers. The replay checks the six directly imported facets, compiles the leaf in a new directory, verifies its artifact digest, kernel-checks it, regenerates the seven inputs and runs the proof and literal Main checks. The normal CLI probes and proof probes run in separate modules.
