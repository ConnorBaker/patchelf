# A growing interpreter and a forced RPATH on the same MIPS executable

The original 471decca MIPS package starts with PT_INTERP and .interp at file offset 404, naming /lib/ld.so.1. The original RPATH is /nonexistent. At f1764a1f the two standalone commands can set the interpreter to /packages/relocated/toolchain/lib/ld.so.1 and the RPATH to $ORIGIN/lib. Giving both requests to that same literal Main instead refuses “interpreter replacement requires placement”. A pre-existing destination retains its mode and bytes; oldmode records mode 750.

The first product in grouped-revision preserves the old direct writer as the first candidate. When that writer refuses a supported MIPS combination, it grows the interpreter and feeds that actual file to the existing class-indexed path setter. Both steps occur in memory. It reopens the counted interpreter and all previously supported main-program page origins, checks the whole ordered MIPS version and initial-object readings against the original, and applies the requested path action to each original role. The unchanged publication chain also checks relocation and OS-program payload retention before writing. A source/application-specific sufficient theorem for all admitted requests remains open. Order.lean proves the operational bind and all-input recovery of the previous standalone growth computation, including refusals. The bind's component successes are premises.

The interpreter changes one component of the program's meaning. Replacing the path changes each original active RPATH/RUNPATH row to the requested tag and counted spelling, retaining the order and values of the other rows and the MIPS debugger operand. The product composes those changes to the original values. It does not require the two intermediate files to agree or the two allocation orders to commute.

| Request | Interpreter first | Path first | Grouped result |
|---|---|---|---|
| $ORIGIN/lib | Interpreter 2008, string pool 1072 | Same placements and bytes | Same file, SHA 8ecc8aad |
| $ORIGIN/./lib | Interpreter 2008, pool 2050 | Interpreter 2240, pool 2008 | Interpreter-first file, SHA a370e6ad |

The upstream 2b4b49d3 patchElf2 also calls setInterpreter before modifyRPath in either argv order. Its own grouped and interpreter-first files agree on these two inputs. Its bytes differ from the Lean output. All successful normal controls in controls.json start the relocated loader and return 46 both before and after moving the package. Removing only the requested loader alias changes the result to QEMU status 255. The retained-page probe opens five sizes from 4 to 64 KiB. A counted interpreter request containing an interior NUL, byte FF and a trailing suffix preserves all bytes in the relocated PT_INTERP extent.

The changed-byte control assigns an OS-specific program header a one-byte read at the old RPATH start. Interpreter-only succeeds, then path-only on that intermediate refuses. Grouped SET in either argv order preserves the destination sentinel and mode 750. The reciprocal header at the unchanged terminator admits the transaction and package execution. The C++ tool also produces callable outputs on the changed-byte control; it allows that unrelated program payload to change. A separate original with the section-name string .dynstr changed to .xynstr makes both grouped implementations refuse while preserving an existing output, withholding an absent output and preserving the original in place. C++ also refuses its standalone interpreter operation on that source. There is no equivalence claim for arbitrary malformed files or publication-time filesystem errors.

## Pre-edit printing

The successor in print-revision uses the existing printInterpreterSection on original section bytes once, then removes the discharged --print-interpreter flags from the remaining foreign interpreter SET. All other edits keep their ordinary order. Previously the presence of the print flag bypassed the standalone growth planner. The four independent i386, armhf, s390 and MIPS originals now emit exactly their original interpreter and successfully place the new one. Each output equals standalone SET. Reversing argv preserves bytes and stdout. A grouped MIPS success and a grouped retained-byte refusal each print once even if the print flag is repeated. See print-controls.json for all raw stdout bytes.

| Lean Main including the two Cli package modules | Modules | Direct imports | Physical | Nonblank |
|---|---:|---:|---:|---:|
| f1764a1f | 107 | 275 | 31732 | 28482 |
| Grouped transaction | 107 | 275 | 31761 | 28510 |
| With pre-edit printing | 107 | 275 | 31766 | 28515 |

The parent's 29954 physical production lines exclude 1778 Cli lines. Both trials change only Flags. The normal Flags/Main reverse was recompiled and 105 inherited sources/facets verified with the complete a492fd4c parent roster. A later direct source rebuild of the historical Flags/Main for additional comparisons produced distinct olean hashes from the parent's compilation. The first grouped refusal and both serial outputs were measured with a copy of the actual frozen f176 tier before any recompilation. The stored graph distinguishes those runs. No new native product was built. An initial guest trial used a pre-existing non-executable destination and returned status 1. The reported controls reran on executable destination mode 750. An initial counted-interpreter final check needed explicit Segment type annotations before any accepted measurements.

## Replay

Use the source and bound f176 Main tier from a492fd4c, the pinned Lean 4.29.1 SDK and POSIX VM support supplied there. Recompile only the product's lean/Patchelf/CLI/Flags.lean and lean/Patchelf/Main.lean against that tier. Put the matching version file three directories above CLI/Flags.lean and select the complete resulting namespace first. The wrapper named command uses lean --load-dynlib=posix.so --run Public.lean with Public.lean importing Patchelf.Main. The baseline wrapper oldcmd selects f1764a1f. The compiler ledger contains source, IR, olean and direct imports. Source fixtures and MIPS guest setup are those of a492fd4c/471decca. No absolute private ELF layout is required.

The run.py, transactional.py and print_controls.py drivers take the stage directory, evidence repository, and pinned upstream executable (transactional.py takes just stage and executable). Stage mips is the decompressed version-filename-origin/source.gz under Git 471decca, and tools holds the QEMU executable plus the cross-MIPS loader and libc as in a492fd4c. The scripts create independent sources, distinct output files and the relocated package. Run Order.lean plus leanchecker Order and use Readbacks.lean on the actual outputs for the emitted MIPS interpretation.
