# Relocation range election on the source and planned LOADs

The source-useful RUNPATH proof on production 091820a obtains two results from each actual relocation table's source lookup. It elects a byte range using the executable LOAD lookup, then checks a numerical unique-owner condition again for that same source. Passing the first result into the byte-retention theorem eliminates the second source check. Keeping the numerical election for the planned LOADs makes this a five-line reduction on the matched four-module closure, 249 to 244 physical lines. The checked alternatives here end at the actual output-side retention guard. The original 69-module public command remains the verified named baseline. [Baseline raw/literal publication](../../verdef-cleanup/ordered-occurrences/joint-5318/host-successors/role-aware-091/README.md) · [Minimal patch](minimal.patch) · [Before and after counts](observed/bindings.json)

A second alternative uses the production lookup for both sides. On the source it interprets the original program headers. For the planned view it interprets the exact fields that will be written, at the original file size. The proof equates this second calculation to the actual emitted file's LOAD reader for any virtual address and length, including its error. The source qualification compares the two successful file spans and requires the elected bytes to survive the scalar updates and string-pool copy. Source Materials alone imply that every old accepted range satisfies this alternative. [Backing transport](projected/ProjectedBacking.lean) · [Range qualification, byte equality and inclusion](projected/ProjectedRoom.lean) · [Actual retention guard](projected/ProjectedJoin.lean)

| Source query | Original range condition | Projected condition | Read result |
| --- | --- | --- | --- |
| Installed true and apt, both nonempty RELA/JMPREL tables | Accepts | Accepts | Each file's two actual spans |
| Extra empty PT_LOAD strictly inside true's 600-byte RELA | Refuses | Accepts | Actual source and planned mappings each return the original 600 bytes |
| Two covering LOADs | Refuses | Refuses | Ambiguous mapping |
| Second LOAD overlapping just part of RELA | Refuses | Refuses | Partial mapping |
| Address without a LOAD | Refuses | Refuses | Missing mapping |
| Zero-length query at a uniquely mapped address | Refuses | Accepts | Empty span; the relocation reader asks for no backing on a zero-size table |

The empty LOAD distinguishes the range predicates on a genuine nonempty demand. It does not establish a larger whole-command source family. Other source guards still apply. In particular, on successor 7542460 that file fails the ordinary class insertion's rounded LOAD collision test even though the normal CLI can emit through another path. [Generated inputs](controls/edges.py) · [Empty LOAD result](observed/absent.elf.txt) · [Duplicate](observed/double.elf.txt) · [Partial](observed/partial.elf.txt) · [Installed true](observed/true.txt) · [Installed apt](observed/apt.txt)

The full projected proof variant costs 51 lines for backing transport, 57 for range/byte/evidence including the inclusion comparison, and 63 for the output-reader join replacing 67. Its tested proof inventory therefore increases by 104 physical lines over that join; the original geometry machinery still serves DYNAMIC. Neither variant changes production code or retires the frozen public proof. The five-line version and the projected source domain are separate choices. No measured runtime speedup follows. [Measured inventory](observed/bindings.json)

A second counterexample concerns byte survival. On true, one byte of a 24-byte JMPREL record occupies the high byte of the scalar receiving the new path index. The low byte changes and the shared high byte remains zero. The public writer emits a result and the production reader accepts the unchanged records, although both range predicates reject that scalar overlap. This synthetic table address is unaligned. No ELF alignment or loader-execution claim relies on it. Separately, moving true's real RELA bytes and pointer together while leaving the old section bytes intact preserves the runtime observation and native startup. Changing the moved record's addend while keeping both its pointer and the old section bytes unchanged makes the production reader distinguish the outputs. [Shared-byte evidence](observed/equal-overlap.json) · [Moved-table and addend controls](observed/geometry.json)

## Replay

Use the pinned 4.29.1 SDK and an ordinary 091820a production build. From the archived 69-source package at commit 50db13d, run its build.py to create the parent proof directory. The following commands take paths to that directory, the actual production Lean project, and the SDK. The input fixtures are hash-identified installed AArch64 true and apt. The two alternatives build in separate output directories. The checker compiles all four affected minimal-variant modules before its endpoint, compiles the independent projected variant, compares every recorded source-reading outcome, and reruns the equal-overlap public writer. The second script also runs the moved native executable.

```sh
python3 replay.py --parent PARENT69 --project PRODUCT091/lean --sdk SDK429 --out NEW_BUILD
python3 controls/geometry.py --lean SDK429/bin/lean --production PRODUCT091/lean --out NEW_NATIVE_OUTPUT
```

## Reopened on the active-prefix reader

On successor 7542460, eager native startup passed for the moved-RELA fixture before and after pathname insertion. Reopening the two synthetic outputs separately shows the old resource and the class writer's result are distinct. The byte-equal scalar overlap succeeds on the actual class writer. For the empty LOAD, the class route refuses, while the public command uses generic fallback and emits a larger file with the requested path and equal relocation records. The flag, class-writer and reader results are recorded separately. [754 control receipt](active-prefix/receipt.json) · [754 geometry and native results](active-prefix/geometry.json)

```sh
python3 active-prefix/replay.py --lean SDK429/bin/lean --production PRODUCT754/lean --research-imports PARENT754/olean --out NEW_OUTPUT
```
