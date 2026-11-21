# Original retention and staged MIPS eligibility

Two standalone f400 commands set OSABI Linux and RUNPATH `/nonexistent`. Both succeed on both original sources. Passing their exact bytes through the 67eb `classActions`, `setClassPath`, and residual-path `publishPathOrNeeded` yields the same files. The actual staged `mipsModePublication` confirms the named and mapped request.

The inputs use separate physical copies of DYNAMIC. In static symbol table 37, ordinal 50 (`__FRAME_END__`) names one byte of allocated section 36. Its file payload, appended beyond the section table, holds zero. Its loaded address selects either ELF identification byte 7 or adjacent byte 8 through the original LOAD. This intentionally separates nominal and runtime origins. It is an ELF-reader discriminator. Guest execution and FreeBSD ABI compatibility were not tested.

| Object VA | Original → after OSABI → after SET (mapped) | Nominal file payload |
| --- | --- | --- |
| 0x400007 | 0 → 3 → 3 | 0 throughout |
| 0x400008 | 0 → 0 → 0 | 0 throughout |

The table holds for all five page sizes. The production object reader represents a zero-filled value by its size and `none`. The source license of the header setter excludes intersecting section **file** spans and non-LOAD program payloads. A separate mapping can still elect byte 7 for a retained object. The final object equality against the original distinguishes the pair; testing it solely from staged to final accepts both. This is a component and sequential-command result; the baseline grouped CLI itself refuses both flags.

There is also a separate role-eligibility control. Start with OSABI 9, stage System V (0), and perform the actual SET. Swap only the two NEEDED indices in the emitted runtime DYNAMIC. The final header, named readings and requested path still agree while the runtime dependency order changes. The grouped and residual-path publishers using the **original** input both write these deliberately modified bytes. The residual-path publisher using the **staged** input refuses and preserves the preexisting destination. The explicit staged `mipsModePublication` refuses too. The writer did not produce this swapped file.

The header and path phases should elect their own active profiles. For a promised original-file observation, transitivity requires the same observed value across both transitions, or a direct original-to-published equality. A successful conditionally disabled check gives no witness. Keep the disk-input cache, permissions and publication decisions relative to the real original. Compute ordered dependency and path actions for each independently selected role. Neither these cases nor those path checks establish raw Nix store-reference scan equality.

Run `python3 replay.py PATH_TO_F400_NATIVE_ZST --lean PATH_TO_4.29.1_LEAN` with the verified 67eb Flags library in LEAN_PATH. This reconstructs both sources, checks the native digest, executes both standalone commands, and verifies the complete role/object receipts. The replay cleans up the executable and ELF files.
