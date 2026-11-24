# Share the ordinary ELF directory reader with the source certificate?

Keep the existing directory reader on release `78b0b97fa`. Calling the same checked reader on ordinary bytes and on an original file plus ordered writes removes 25 lines from the 67-line wheel directory certificate. After paying for the ordinary interpreter, its laws and its other proof clients, the complete distribution shrinks from 7,107 to 7,104 physical Lean lines. The ordinary command grows from 4,121 to 4,161. The comparison does establish which original observations can be shared across both stages of a real versioned package relocation. [Complete candidate](candidate.patch) · [All-input equations](Scope.lean) · [Release manifest](../../../../resolution-note/repeat/direct-bounded-rename.json)

## Whole-distribution accounting

The release has 110 C++ lines and 18 lines of Lake configuration in addition to the Lean figures. All three variants keep those sources. The inventory walks the project imports from `Main` and the registered `Audit`, counting each source file once, including proof declarations physically in ordinary imports. The release measures its audit driver separately. [Inventory program](inventory.py)

| Consumer or construction in the registered graph | Selected | Shared directory |
|---|---:|---:|
| CLI, argv and publication | 396 | 396 |
| DYNAMIC observations, storage choice and realization | 1,970 | 1,979 |
| Header, section and byte acquisition | 508 | 539 |
| String pool | 180 | 180 |
| Interpreter and stack | 341 | 341 |
| Cache notes and package search | 389 | 389 |
| Symbol, version and hash operations | 337 | 337 |
| **Ordinary command** | **4,121** | **4,161** |
| Registered library proof sources | 646 | 646 |
| Original fitting names, resident replacement and compound wheel clients | 1,379 | 1,336 |
| First-name and Nix package clients | 423 | 423 |
| Public file, flag and cache clients | 538 | 538 |
| **Complete union** | **7,107** | **7,104** |

The 1,970-line DYNAMIC module already shares its stopped-row and role-indexed string readers. Lines 332–643 interpret distinct initialization, relocation and pointer observations; lines 1047 onward include storage and placement choices. Reading a complete section cannot recover which pointer target a loader selects, whether a write targets the relocated active table, or which named entry a public query selects. The previous stopped-window trial saved 197 lines by asking the caller for its projected result. An ordinary shared-name change left every checked numeric row intact while changing the SONAME. That prior comparison measured the extra cost of retaining the structural implication as well. [Stopped-window comparison](../../../../debug-source/stopped-view/source-projection/README.md)

Here the duplicated computation really does read the same ELF header, table descriptors, row bytes, DYNAMIC geometry and linked string pool. Three scopes isolate the price of sharing it.

| Executable design | Ordinary difference | Complete difference | Compiled comparison |
|---|---:|---:|---|
| Pass the bounded table window reader into the existing table decoder | +6 | +4 | 703 with every registered root |
| Polymorphic table and directory traversal using Lean's `Monad` and `MonadLiftT` | +12 | +19 | 703 with every registered root and four wheel files |
| Use one actual `Acquisition.Query` for the entire linked image | +40 | −3 | 78b, native command, full fresh audit and four wheel files |

The first design still has two implementations of the enclosing directory traversal. The second requires three interpretation laws to connect the ordinary `Except` run to the window-acquisition run. The third moves the existing free query and evaluator below the header module and uses Lean's `ExceptT` bind and lift directly. In the last design Header grows by 73 lines, AreaQuery shrinks by 42, and Dynamic grows by 9. FileReading, NeededGeometry and WheelDirectory save 13, 5 and 25 lines respectively. Local and ForcedGeometry still consume the actual original source geometry. The named path check still needs `projectedTable`, even though the linked image no longer reconstructs the two table loops. [Smallest prototype](bounded-table.patch) · [Monad prototype](monadic-table.patch) · [Maximal sharing](candidate.patch)

## What the shared interpretation proves

For every byte array, `table_eval`, `directory_eval` and the candidate's `image_eval` give the old ordinary return expressions, including which error wins. For every original and ordered write list, `sparse_eq` gives the checked original-window interpretation, and `tableCases` gives the previous stride, nonempty-count, room and row checks. Under the actual original 64-byte header license, `licensedImage` proves equality of the complete sparse image interpretation with `oldAreas` on original bytes. That expression acquires both old table specifications, reads their projected windows, selects the stopped DYNAMIC and then reads the linked pool. An oversized or failed acquisition remains a refusal. For all original inputs, `predictedSource` proves that the candidate’s actual `Wheel.predicted`, after erasing its proof witness, equals this original computation guarded by original write bounds, original head room and the original per-assignment license. The write bounds ensure the size parameter also describes the emitted file. [Checked algebra](Scope.lean)

The 33 public registrations rebuild and pass their existing type/axiom audit on the candidate. The source-domain comparison above covers the erased acquisition program. We did not construct a cross-release equality of the entire old and new dependent `Wheel.construct` values for arbitrary files. The exact public file and both write lists are checked on the four compiled scenes below. The 3-line difference therefore gives an optimistic design comparison even before charging a maintained migration theorem. The independent comparison proof adds 169 lines if distributed alongside the 7,104-line graph. Replaying the original dependent wrapper directly also encounters a Lean matcher equation for the successful geometry witness; tests of the erased interpreter and rebuilt constructor have the narrower scopes above.

A genuine GNU source discriminates the early original license from final-value equality. Writing the original SYSV OS ABI byte is licensed. Writing the valid Linux OS ABI byte first, then restoring SYSV, produces the identical complete ELF and reads the same final directory. The existing per-assignment header policy refuses the second list. Neither test executes an intermediate file. [Executable check](HeaderLicenses.lean)

## Public package behavior

GNU cc linked a versioned provider and four consuming DSOs: one or two NEEDED entries, each with the hashed provider spelling already stored or requiring growth. The two-stage command forced an RPATH of `$ORIGIN/../relocprobe.libs` and replaced the original NEEDED and version-provider spelling. On every original, the selected and candidate binaries emitted exactly the sequential midpoint/final reference result. Running with `--print-rpath` printed the original path, and both invocations gave identical bytes. Removing the renamed library made a fresh glibc open fail for that library. Installing it at the indicated relative path made a fresh process call the versioned dependency and return 73. The generated input embeds its private provider directory, so hashes refer to one realization of the fixture. [Cold replay hashes](result.json)

The Lean constructor returned 2+11 ordered writes in each growing case and 2+2 in each resident case. The already-forced midpoint and long first-stage request retained their original certificate refusals. These are tests of the compound ordinary command and reconstructed wheel package, independently of the table laws. [Package runner](packages.py) · [Canonical GNU fixture recipe](../../wheels.py) · [Exact certificate probe](../Probe.lean)

Use `python3 replay.py` with Lean 4.36.0-rc2 on PATH, GNU cc and Python pyelftools. The replay reconstructs the release from Git, builds the candidate, checks both kernels and runs both binaries. Give `--shipped /path/to/patchelf` to reuse a selected native matching the release digest. For offline replay, `--batteries PATH` accepts a matching dependency checkout; the script verifies its Git revision and tracked sources and rebuilds its facets. The routine uses its own temporary directories. [Replay](replay.py)
