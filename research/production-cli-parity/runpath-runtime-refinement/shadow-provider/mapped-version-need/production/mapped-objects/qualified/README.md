# Declared object observations from source-selected cells

For an i386 dependency replacement on production `136f2c8e`, the source
`MappedRequirements.elect` result provides the original object locations,
section-file values and initial mapped values. Its section and loaded views
can contain different bytes at one virtual address. The source proof follows
the ordered page mapping, then opens the emitted image at its own header and
re-elects its section tables, object declarations and LOADs. The printed
application of `observedObjects_spelling` is kernel checked on Lean 4.29.1.
[Original election and object payload](ObjectRole.lean) · [Symbol/section re-election](ObjectElection.lean) · [Source-to-output theorem](ObjectProjection.lean).

The original file supplies the read licence through the existing
`StoredNeeded.Licensed` predicate. A write overlapping an observed byte can
satisfy that licence when it requests the original byte. It is sufficient
to have a wholly affine readable mapping for each source object, or a
last readable zero-filling layer covering the whole object. Partial split
objects still use the ordinary reader in production. The theorem's
applicability to these split objects remains open.

**One physical name replacement.** On all four existing same/shadow
object/provider inputs, the original role, pool spelling, header/SHT licence,
symbol-cell licence and object coverage succeed. The ordinary executable and
the spelling constructor give identical bytes. The reopened complete role
interpretation also matches the requested effect in each execution. The
compiled theorem derives successful spelling and the reopened object
projection from the original resources. For these four single-key inputs,
ordinary command selection and the other retained role checks remain
execution results. The previous two-live-object source fails the actual
spelling licence. [Source test](ObjectCase.lean) · [Finite outputs](results.json) · [Initial guest controls](../README.md).

**Two simultaneous replacements.** The existing source qualifier for the
actual public two-key command previously accepted only empty declarations
of sized objects. Its `ProjectFile` now consumes both source-derived
object-location and object-value proofs. The rest of the command,
including the argv, cache checks, publication effect and prior candidate
selection, uses its previous definitions. Six controls add a sized static
object to the original swap fixtures. Four obtain the complete source
certificate and run as real guests with return value 35 before and 88
after. Two refuse and preserve the destination. On the source without a
declared requirement count, the word at the chosen apparent conflict site
stays intact. The other source's indexed write conflicts there. The
unchanged role-symbol projector still restricts runtime-demanded symbols.
[Two-line caller change](ProjectFile.patch) · [Object producer](ProjectObjects.lean) · [Public result projection](PublicObjects.lean) · [Source generator](swap-objects.py).

**Coordinate check.** Starting with a shadow object, move its virtual address
from 34212 to 34308, its nominal file address from 5540 to 6148 and its
mapped file origin from 21924 to 22020. Copy both view values and redirect
the guest's actual read to the new address. The same object observer
returns equal, and both guests return 8. Change just one selected byte
and it returns unequal, with guest value 9. Object identity and both
ordered values are observable; this case permits distinct coordinates.
All observations precede dynamic relocation of object data.
[Generator](coordinates.py) · [Actual comparison](CompareCoordinates.lean).

**Cost.** The compiler-selected research and production cone of
`WritePublic136` changes from 137 modules / 28,144 lines in the immutable
parent to 139 / 28,278. The first joined version used 28,360. Factoring
the source-role and per-object data proof reduced the increase from 216
to 134 lines. All three contain 85 production modules / 25,132 lines.
The broader finite profile costs proof code. Production retirement is zero.
[Compiler counts](results.json) · [Original public caller](../../../original-occurrence-success-136/README.md).

Run `python3 replay.py --help` for the explicit paths. Supply the parent
`dabd3157` proof build and `136f2c8e` product, the directory containing
the four same/shadow inputs and its providers, and the directory with
the two original swap inputs and providers. The replay starts in a fresh
directory, recompiles both public proof entry points against the replacement
producer, and verifies the ordinary editor and guests on six new inputs.

Use the parent replay’s `absent/input.elf` and `count-one/input.elf` as the respective files `--swaps/absent` and `--swaps/count-one`, with the matching libraries under `--swaps/a`. The ordinary single-provider fixtures also use those directory names. Root’s first replay used those inputs and correctly failed at the generated fixture digest. The runner now verifies both original digests before compiling.

[Source-qualified interpretation of both changed string pools](projected-pools/README.md).
