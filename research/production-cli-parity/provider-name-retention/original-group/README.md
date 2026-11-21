# Apply the SET and rename to the ordinary command input

A linked and a mapped DYNAMIC table share the start of a string pool but select different names and pool extents. The mapped table has a DT_FILTER at index 29, the last character of the original RUNPATH `$ORIGIN/a`. Requesting `--set-rpath '$ORIGIN/b' --replace-needed libchoice.so VER_2` changes the path and dependency. It preserves the original filtee name `a`. The original i386 command uses a fitting path edit followed by a successful dependency edit. Checking the latter against its own input loses the information that `a` changed to `b` during the first edit. [Generator](generate.py) · [Actual local and end-to-end readers](Stages.lean) · [Six source and final observations before the fix](select-six.log).

| Stage or result | Selected mapped RUNPATH | Selected mapped NEEDED | Selected mapped FILTER |
| --- | --- | --- | --- |
| Original `e98ed1738` | `$ORIGIN/a` | `libchoice.so` | `a` |
| Actual path stage `d8d9a4214` | `$ORIGIN/b` | `libchoice.so` | `b` |
| Previous ordinary result `cedcaaf90` | `$ORIGIN/b` | `VER_2` | `b` |
| Original-qualified result `f740e533d` | `$ORIGIN/b` | `VER_2` | `a` |
| Native upstream result `a5bc5d98b` | 20 Z bytes | 33 Z bytes | 12 Z bytes |

On the original, the selected linked DYNAMIC starts at 0x3f54 and the mapped one at file offset 0x6f54. The mapped FILTER at 0x6fdc selects offset 29 in the pool at 0x1000. The two RUNPATH fields select 21. The repaired file assigns both paths to 8 and selects 31 for NEEDED and the version-provider name. The now-unused dependency spelling previously occupied 8. The original path spelling remains available at 21, including the selected filtee at 29. The linked role has no FILTER. Changing only the filtee index to 30 or 31 selects the unchanged empty string or `VER_2` and keeps the prior ordinary output. With an additional unreadable mapped AUDIT index 250, the repaired file `49ead1b4c` retains the successful FILTER and the absent AUDIT. An intermediate candidate `92131088e` refused that source. [Six final outputs](select-final.log) · [Actual command](Select.lean).

A guest can observe this difference. Two search directories both supply the requested dependency. With only filtee `a` installed the original and repair return 35, and the prior file attempts to load missing `b` and exits 127. With only `b` installed the prior file returns 88 and the other two require missing `a`. Both alternatives still differ when both filters are installed. Upstream could not load the 33-byte Z dependency in this setup. The independent replay checks native editor outputs and 32 guest runs, including eager binding. [Guest inputs, matrix and commands](guest/README.md).

## Meaning, normal caller and scope

Product `b373e15d4230cfea1f39afddb2dc28ffac3fc745` extends `6a3453d7281a7ed69f8bf580b7eefad799bf5c70`. The normal successful path branch for grouped foreign SET+rename now gives `originalProviderSet` both the actual command input and the serial proposal before publication. Its i386 source observation is the existing nine-tag `providerRows`. Each dynamic role contributes the ordered tagged results of individual string lookups, including absent lookups. The desired role is computed using the existing dependency substitution and `observePathRole.setPath`. Rename acts only on NEEDED entries. SET replaces the path component with its requested mode and text through the first NUL. This projection preserves the order and multiplicity of nonpath entries, and intentionally permits a different interleaving of path and nonpath entries. The provider-only command requests exact order and multiplicity of the entire array. [Projection and commutation proof](../../../lean-api-audits/mixed-plan-feasibility/provider-commutation/README.md).

A passing serial proposal remains byte-identical. If it fails the composite observation, the narrowly elected ordinary single-rename RUNPATH request retries the shared source planner on the original. When the two physical pool origins agree but the longer declared interval falls outside its section owner, their common prefix can still hold both actual path writes. The existing spelling-window source license now applies to that prefix; provider occurrences retain their original full per-role pool coordinates. Source names, mapped symbols, version reads and file-owner constraints contribute the original byte requirements for each candidate assignment. Two requested words that write the same physical byte must agree. Existing successful full-window enumerations retain their precedence. The partial-name retry can retain an out-of-range original index as absent because these edits keep pool length fixed. An in-range unterminated name still excludes this constructor.

The branch leaves a proposal unchanged if the original view or original structural role election fails or it lies outside Linux/i386. A failing preceding provider operation can return before this new choice. The retry admits one simple ordinary SET+replace spelling, preserving other requested actions by declining a retry it cannot interpret. Pointwise role action correctness, deriving actual source licenses, and the successful file publication are distinct obligations. The finite examples here execute the complete caller. The older source-qualified family that enters on path-stage refusal does not establish this new fitting-stage success. [Exact product import and facet bindings](selected-bindings.json.gz).

## A source restriction that remains

Provider-only requests need no path change. For three source layouts the fixed-site fallback still demands a path when it is absent, selects exactly one path when two are present, or requires two distinct electable sites when both roles share one. On each input the actual ordinary command refuses and leaves a sentinel unchanged. Transporting the corresponding layout change to the baseline repair yields a file accepted by the original nine-name array equation and by the dependency, mapped version, object, operand and relocation observers. A fourth same-pool transport fails the nine-name equation. These files distinguish implementation preconditions from package requirements. [Construction and actual readers](Boundary.lean) · [Execution](boundary.log).

## Costs and replay

| Main graph | Modules | Physical lines | Nonblank | Direct imports |
| --- | ---: | ---: | ---: | ---: |
| 60b7 complete-name reader | 144 | 33,473 | 29,994 | 337 |
| 6a345 partial-name reader | 144 | 33,497 | 30,011 | 337 |
| b373e original grouped composition | 144 | 33,531 | 30,043 | 337 |

The product changes two files by 50 additions and 16 deletions. No new module enters Main. Both the parent and the successor retain the same outputs, diagnostics, destination modes, and collected observations on 51 older ordinary commands. This is a 34-line increase for the repaired original-domain behavior. [Full normal grid](grid.json) · [Parent bindings](parent-bindings.json.gz).

Run `python3 -B replay.py --repo RESEARCH_REPO --sdk LEAN_4_29_1_BIN --donor VERIFIED_6A_VM_PREFIX`. The replay hashes the complete parent, re-elaborates the three affected modules, verifies every imported product interface and compiler facet, checks Main with leanchecker, rebuilds the inputs, and executes the normal caller on both products. [Replay](replay.py).

The separate `ProviderSuccess.provider` theorem derives the successful target view and ordered partial-name reads from enrollment of the source and any successful return of the actual `checkedProvider`. Its success can come from the serial result or an original-derived placement after serial refusal. The unchanged-bytes fast path reuses the source read. Provider-only calls pass no path request, so the further protected-word retry guarded by a present path is unreachable in this theorem. The all-success consequence can establish what an earlier preferred dependency result contains while the grouped source proof independently determines whether that result qualifies for publication. [Actual theorem](Success.lean) · [Exact reached proof graph](success.json).
