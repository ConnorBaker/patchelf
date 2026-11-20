# Counted NEEDED removal on the MIPS runtime views

Production `41e772d7` extends `5dfb78bf` to remove a dependency found only by a mapped MIPS DYNAMIC consumer. The source theorem reaches the literal command `--remove-needed libfoo.so --output OUT INPUT`. Given the qualified original and successful read of INPUT, the actual process performs the expected write and permission update, with the ordinary error behavior if either fails. The output preserves the physical linked strings on this source family. Each previously elected MIPS page and origin sees its own ordered string list filtered by the request, and its debugger slot still designates the source address. Both original files exercise five page sizes and ten roles. [Source conditions and reached-command proof](sources/Join.lean)

For the ordinary and MIPS branches, the product now uses one `neededAssignments` operation on a table, its string pool, the original file and the counted request. Both call `DynamicRows.assignments`, which computes the stable ordered subsequence, moves the original terminator, and adjusts a retained slot-relative debugger word for its new ordinal. The MIPS alternative merges the resulting byte equations across independently elected source tables and checks compatibility on overlaps with each other and retained source reads. The ordinary candidate still wins when it satisfies the source MIPS role demands. The compaction planner is directly available to the certifier. The primary source witness obtains the original linked reading and early-return identity from the same dependent ordinary plan. [Primary witness](sources/PrimaryIdentity.lean) and [production source pin](manifest.json)

The proof closes the mapped-only family, including sources where the same named dependency is absent from the physical table. It uses an actual source predicate over original geometry, role-specific first-terminator row encodings, writable debugger destinations and finite byte equations for original observations. The source conditions never call a target guard. A positive role readback is accompanied by publication of the same bytes through the regular CLI. Broader class, arbitrary flag combinations and dynamic provider lookup outcomes are outside this theorem. The certifier has a fixed literal operand. The byte-operand controls exercise additional inputs of the actual program. [Qualifier](../sources/Certify.lean)

| Original request or resource | Previous production | Joined production |
| --- | --- | --- |
| Mapped-only removal, another dependency still provides foo | Refuses, destination intact | Removes dependency, guest exits 46 |
| Mapped-only removal, sole provider of foo | Refuses, destination intact | Removes dependency, guest exits 127 with missing symbol |
| One physical table, two pools demand different rows | Refuses after comparing MIPS readings | Refuses because shared byte assignments conflict, destination intact |
| Same table, same requested deletion in both pools | Succeeds, guest exits 46 | Same output and guest exit |
| Name absent from both | Identity, guest exits 46 | Same identity and guest exit |
| Mapped-only invalid UTF-8 spelling, literal FF operand | Refuses | Removes the exact byte name, guest exits 46 |
| Same file, replacement UTF-8 spelling or FF name plus NUL and suffix supplied by response file | Identity | Identity |

The guest controls compare both production executables in the same MIPS GNU/Linux environment and the same filesystem of dependency providers. The independently computed certified outputs match the entire ordinary output files. [Guest results](guest.json), [counted byte results](counted.json), [independent checks](../../source-compaction-review/joined/README.md)

The full production main closure grows from 26,284 to 26,344 physical lines on the 5df parent, with 90 modules in both. Its three changed source files add 74 lines and remove 14. The scoped proof and certificate closure goes from 1,428 physical lines on historical 68 to 1,337 on the joined product. The proof-local `Plan` module disappears, the source witness shortens from 81 to 37 lines, and the ordinary command proof consumes the named composite producer. Combined product and MIPS proof now total 27,681 physical lines versus 27,735 on 68. The separate counted-deletion proof, native harnesses, C glue, upstream utilities and SDK are separate from those two matched caller totals. Each source role currently reads its registered strings before resolving its NEEDED rows, and a primary winner's MIPS role check is repeated at publication. [Measured caller counts](cost.json) and [module inventory](manifest.json)

To replay, build `patchelf` in a clean worktree at the manifest's production commit with Lean 4.29.1. Run the following using this document's directory as the working directory. The script verifies the product source checkout, each proof source hash, each original fixture and the complete emitted files. For native controls, regenerate the two fixtures and shared-table file with the linked predecessor package and use its cross-MIPS QEMU and GNU/Linux sysroot.

```sh
python3 replay.py --sdk "$sdk" --product "$checkout/lean" \
  --writer "$checkout/lean/.lake/build/bin/patchelf" --out "$fresh"
python3 guest.py --old "$old" --new "$new" --ordinary "$ordinary" --shared "$shared" \
  --qemu "$qemu" --sysroot "$sysroot" --out "$guest"
python3 counted.py "$ordinary/also-suffix.in" "$old" "$new" "$qemu" "$sysroot" "$counted"
```

The ordinary proof scripts and the evidence sources are pinned separately from the production branch. The MIPS/large-page Automake controls were previously run under their genuine targets. This successor's evidence covers the explicit focused cases and makes no new whole-suite claim. [Prior source-qualified product](../README.md) and [shared-table fixture generator](../../shared-table-pools/replay.py)

The extracted row operation also preserves the entire previous ordinary pure deletion computation, including errors, for every file and every list of counted operands. Both `same` and `same_remove` are definitional equalities against the pinned 5df source bodies. The duplicated old definitions here are comparison material outside the executable and its useful proof closure. [All-input comparison](OriginalNeededPlan.lean)

The ordinary raw NEEDED and MIPS proofs can be imported together on this exact production tree. The ordinary family derives addition, changed removal, and counted-name identity through its own source qualifier. The MIPS proof reaches main on its two mapped-only files. The two source domains stay explicit. The joint import checked five public declarations against the three standard Lean axioms. The two proofs consume identical source and compiled artifacts for their shared metadata interpretation. [Joint import](Joint.lean), [source union and costs](joint.json), [axiom report](joint-axioms.txt)
