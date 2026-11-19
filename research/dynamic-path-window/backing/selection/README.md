# Reading the relocated DYNAMIC through the emitted ELF header

The [association and retained-string experiment](association/README.md) follows the emitted numeric section link, compares it with the runtime mapping, and derives header representations from the bytes required by the surviving readers.

For a sole leading RPATH or RUNPATH, removing the path takes the tail of the ordered entries. A useful test of that equation starts at byte zero of the output. Lean proves that, given the source and placement conditions below, the actual preparation returns bytes and the following computation on those bytes returns exactly the tail of the source reader's rows. The file supplies the byte order, table location, program list, LOAD mapping, DYNAMIC address and termination. [Joined construction and interpretation](PreparedDynamicHeaders.lean), [runtime traversal](BackingDynamicReadback.lean).

```lean
do
  let (order, header) ← runtimeHeader target
  let programs ← readPrograms target order header
  readDynamic target order programs
```

The same theorem rereads the entire section table from the emitted bytes under that recovered header. It preserves section kinds in order. The row at the source reader's selected index has the same physical start as the moved program view. Its capacity follows a stated realization policy. Keep the old section extent when it fits in the moved backing. Otherwise use the size of the complete program extent. An observer that retains the wider raw capacity would require a different realization or more backing. [Paired fields](PairedHeaderFields.lean), [section reader](PlacedSectionKinds.lean), [retained capacity](BackedSectionCapacity.lean).

The hypotheses include a successful source Boundary, a tight DYNAMIC extent, a source LOAD containing that extent with matching file and virtual displacement, bounded and separate header tables starting at or after byte 64, representable offsets, disjoint eight-byte header writes, and a sufficient output budget. These are sufficient conditions for this construction. The public removal caller additionally interprets strings, linked sections, hashes and versions. Its final success on arbitrary inputs satisfying these conditions is open. [Source inputs and exact conclusion](PreparedDynamicHeaders.lean), [public caller](../ScopedBackingRemoval.lean).

## What broke the old writer

The source reader already chose the section associated with PT_DYNAMIC. The old writer tried to recover that choice from allocation flags, virtual displacement and containment. Clearing the allocation flag on the selected section left its old offset in place. The executable source reader still accepted the fixture. Repairing only that offset restored both path-removal checks. A second control enlarged the section to 8,192 bytes. Moving just its offset then placed its end past EOF. Moving the offset and using the backed 432-byte extent restored acceptance. These cases describe the admitted reader domain. [single-change repairs](repair-controls.json), [current owner-directed writer](../BackingPlan.lean), [before/after controls with file hashes](variants.json).

| Change to the original selected section | Previous public call | Current public call |
| --- | --- | --- |
| Clear flags, zero its address, or exchange rows 17 and 26 and clear flags on the selected row | Rejected each | Accepted each, selected the moved owner |
| Increase extent from 432 to 448 within the backing | Accepted | Same output bytes, extent 448 |
| Increase extent to 8,192 beyond the backing | Rejected | Accepted, extent 432 |
| Shorten extent to 16, excluding the terminated source rows | Rejected | Rejected |

The seven previous fixed-placement cases and eight previous placement-choice cases reproduced their recorded outcomes and output hashes. The table covers additional paired executions. The smaller proof of the same program-row readback law removed three schema imports and reduced that proof's dependency cone by 393 physical lines. Across this experiment the selected source union still **grew by 1,454 lines** (14,431 to 15,885). The CLI import cone grew by 233 physical lines. These measurements include proof source and existing imports. The research work has retired zero lines of production code. [Source counts and compilation bindings](results.json), [row projection](ProgramOffsetProjection.lean).

## The next reader

Follow the section reader's numeric link to the string-table owner. Its first and last bytes, bounds, and effect on the strings read by actual consumers matter. Merely moving a section header cannot prove those bytes retain their meanings. The experiment below tests a required byte shared with a file-header write. Charge any proposed transport law against the complete caller before extending the proof tree. [Section association](../../../design-audit/owner-qualified-design/integrated-construction-trial/producer-reassessment/construction-reset/semantic-construction-review/consumed-replacement/source/AssociatedDynamic.lean), [design review](../../../denotational-design-review.md).

### A required NUL can share a header byte

A source accepted by the Boundary reader puts the first byte of the linked string table at offset 131,138. This is also byte 2 (counting from zero, little endian) of the writable LOAD's eight-byte file offset in the PHT. Extending the string table backwards and adjusting positive name references preserves the referenced texts. Lean evaluated every hypothesis of the joined theorem on this source, including pairwise separation of the writer's header fields. Moving the LOAD to 258,048 changes the shared byte from 0 to 3. The runtime reader returns the expected tail. The complete Boundary reader rejects the missing initial NUL. Shifting the input pool start to the next byte gives a positive control under the same broad overlap. [Fixture generator](make-pool-control.py), [actual reader and hypothesis probe](PoolPlacementControl.lean), [observed results](pool-results.json).

The conflict yields an equation. With this row order and this stationary pool, byte 2 of the encoded sink must be zero. Admissible sinks in the header-excluding placement class are 258,048 plus multiples of 65,536. Their byte 2 takes the successive values 3, 4, …, 255, 0. The first compatible sink in that class is 16,838,656. Using it produced a 16,842,784-byte buffer, recovered both NULs, and passed the actual removal and version checks. The source string table overlaps multiple header writes even in this successful layout. Requiring disjoint storage would discard it. [Actual computation](PoolPlacementControl.lean), [resource and output record](pool-results.json).

Keeping the 258,048 sink and exchanging the writable LOAD row with the NOTE row produces a 262,176-byte witness on the **same** source. LOAD order stays fixed. The selected PHT address remains 196,608, the elected RX bytes agree, and both removal checks pass. A control using the neighboring pool's output also passed the removal checks and retained that address, but changed the elected RX bytes. Passing only the removal checks would have concealed an observable difference. The row exchange changes raw PHT order and is outside any contract that retains that order. These observations establish a bounded packaging result. [Comparison using the project readers](ComparePoolPlacement.lean), [exact cases](pool-results.json).

The source-only layout choice below computes this agreement for two elected byte observations. For the fixed-order writer the source-side condition on the shared byte is exact on this fixture. Adding it to universal ELF validity, or treating the 16 MiB allocation as a lower bound on removal, would each contradict a successful control.


## Executable selection from byte agreement

The pool mode reads the pool owner from the source Boundary. It checks the runtime address against the candidate LOAD mapping and considers a stationary, source-backed string table. For each candidate order, pull the two required NUL coordinates back through its header permutation. At each resulting coordinate, interpret the checked source header words over the source bytes. Accept that order precisely when both values are zero. Fixed order is tried first. The alternatives exchange one whole PHT row with the unique NOTE and keep the LOAD subsequence. A successful selection carries a Lean proof of the compatibility equation. The same byte-index function constructs the selected output. The emitted-endpoints theorem proves the two reads from those bytes. The full public caller then decodes and checks its registered effects and RX/PHT observations. [Executable selection and proof](StationaryPoolChoice.lean), [byte-origin law](EmitPrefixByte.lean), [exchange](NoteSwapRemoval.lean), [shared certification](../ObservedRemoval.lean).

The first fallback always exchanged the writable LOAD with NOTE. That failed when the shared NUL was in the DYNAMIC program header's own offset. The final selector chooses DYNAMIC/NOTE for that input and RW/NOTE for the other conflicting inputs. A separate fixture places the terminal NUL in the RW offset. Fixed order yields first/last values 0/3 and fails the actual terminal check. The selected layout passes. On the one-byte-shifted source, the selector chooses fixed order and emits exactly the old successful bytes. All three conflicting sources fit the same 262,176-byte budget after selection. [Terminal control generator](make-terminal-control.py), [initial and DYNAMIC-slot generator](make-pool-control.py), [exact source and output hashes](pool-results.json).

This search covers fixed order and one NOTE exchange. Its certificate covers the two endpoint demands. Full source-derived acceptance still requires proving the actual section association, string observations, versions and elected PHT/RX meanings for the selected layout. The tests used the bounded project readers. Native loading, raw program-header order preservation and production migration have separate obligations.

For local replay, resolve the source fixture from the parent directory's baseline results and the build directory from this directory's results. Set LEAN_PATH to that build directory's imports and invoke the pinned Lake from the mathlib checkout. The public entry point accepts INPUT OUTPUT PAGE BUDGET pool. The six earlier owner controls can be replayed directly with [replay-variants.py](replay-variants.py). The frozen build depends on the local research source closure recorded in results.json.
