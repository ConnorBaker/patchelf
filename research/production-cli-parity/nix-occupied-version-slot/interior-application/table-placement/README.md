# Keeping the original program table usable through strip

Three native programs elect application bytes in interior file gaps. On the two primary sources the growing SET command has a feasible placement with a fresh string pool. The held-out source also needs the program-header table placed outside its original application gap. The examples exercise independent obligations for the requested RUNPATH, the application read, and the loader's complete program-header read. [Source guests](../README.md) · [Held-out guest and generator](../../whole-1b8780bc/interior-stamp.py)

| Layout | Original application read | After GNU strip |
| --- | --- | --- |
| Original or upstream | Three successes | All three reach the guest. Its unowned application bytes are gone. |
| 1b ordinary | Three failures | All three reach the guest. |
| Fresh string pool, compact PHT policy | Two successes. The third marker moves to 146,988. | No guest reached. |
| Fresh string pool, keep the newly mapped PHT | Three successes | All three fail before entering the guest. |
| Enlarge PHT at its original offset | Three successes. Every byte of each original gap agrees. | All three reach the guest and return the same results as stripping the original. |

On the last layout the loader's auxiliary vector and glibc both point to the whole 560-byte table. Its bytes equal a file read at offset 64, before and after stripping. The retained NOTE groups, interpreter and EH frame program payloads agree with the originals in the Lean comparison before stripping. Every published RUNPATH and complete parsed dynamic string pool also passes the same checker and comparison as the other research candidates. The experiments cover the pinned native AArch64 ELF64 files and GNU strip version in the receipt. [Full results and compiler inputs](final.json) · [Loader observer](program_table.c)

The placement computes the new table extent from the original count. Moving the interpreter and every participating section of an eclipsed NOTE group makes room. The existing growth, dynamic-address and symbol-transport functions consume the same edited model. The original readable mapping must cover the expanded table, and moving a section requires agreement with its elected owners. In the extra-owner control a second real PT_NOTE starts at the second note record, beyond the table-growth boundary. The original guest still succeeds. The candidate refuses because simply moving the first NOTE owner would strand the second. This is a supported source restriction. A different placement or transport of both owners could succeed. [Placement](../TableRoom.lean) · [Extra-owner generator](second_note.py)

The growth runner checks the emitted file dynamically. The finite results establish feasibility. They do not derive public growing-command success from source resources or establish loader equivalence across platforms. The independently useful fitting theorem is separate. [Certified fitting operation](../FixedRead.lean)

Run the replay with the 1b proof import directory, matching SDK, pinned upstream executable, a fresh work directory, and a JSON list of cases. Each case supplies `label`, paths `original` and `ordinary`, the guest's `argv`, and the half-open original `gap`. The two primary case generators record these values. The held-out guest accepts no arguments and its elected gap is [2868, 64848). [Replay](replay.py)

A raw, independent symbol-table read compared section-symbol identity, all non-value fields and displacement from the declaring section in each pair. The four static symbols for the interpreter, both NOTE sections and the dynamic string pool point at their new owners on all three files. The extra-owner case and its refusal are recorded alongside the positive controls. [Independent symbol reader](section_symbols.py) · [Results](owners.json)
