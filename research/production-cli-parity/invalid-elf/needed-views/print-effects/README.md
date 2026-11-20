# What reaches stdout, stderr and the destination file

At f1669f74 the pure query returns either a section-level error or an ordered array of individual dependency-name results. A valid early name and an invalid later index therefore have a different meaning from a file that cannot supply the named table at all. The emitted unit is the original byte string followed by one newline. No UTF-8 conversion is involved. [Executable source and kernel-checked equations](NeededTrace.lean) · [matched public query controls](../README.md)

The theorem `printed` equates the production `printNeededLines` IO action with the following interpretation on every view and input. Select the prefix of valid names before the first row error. Perform the production `flagLine` IO action once for each prefix element in order. Then return normally or raise the selected error. A write can fail before any later name or row error is reached. The structural equation `elected` obtains the row results from the source section selections, their bounds and alignment, the pool's final NUL, and the records read by the production format. Its successful branch does not require every string offset to be valid. `first_error` shows that the suffix after the first erroneous offset makes no contribution.

The proof uses the standard array-to-list `forIn_toList` equation and the concrete IO bind with its two outcomes. Representing the answer as a single `Except String (Array ByteArray)` loses the successful prefix. A state-transformer trace would still need a proof connecting every event to the actual stream write. The present theorem uses those stream writes directly. The value of the pure query describes intended actions; buffered writes may be accepted without the external destination receiving bytes. [Pinned Array lemmas](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/lean/Init/Data/Array/Lemmas.lean#L4422) · [Lean IO state transitions](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/lean/Init/System/ST.lean#L73-L103)

The theorem `escaping_error` also covers the complete `runFlags` dispatcher. Every escaping IO exception is the error returned while attempting to write the diagnostic for an earlier exception. This includes failure of the diagnostic stream itself. It preserves the actual stream action and resulting world. The theorem does not assign a diagnostic string or a status to a command before that action runs.

## When a failed command has already changed a file

The equation `reported_after_publication` starts at the real `publishPathFile` for a changed edit for which `keptUnnamedSymbol?` selects a warning. If `publishFlagFile` fails, its resulting world and error are returned. If it succeeds, the actual stderr action starts in the world returned by publication. This characterizes the warning boundary. It makes no atomicity claim about the internals of file writing, chmod, or output streams. The post-edit selector is used here to describe an observed warning on an already calculated candidate. It does not define applicability of the path transformation.

Eighteen subprocess controls ran the two pinned executables with distinct input and destination paths. The shared objects in the fixtures are local test artifacts. Each visibly changed output was opened again with the CLI. [Source hashes, stdout bytes, stderr, status and reopened paths](observations.json) · [runner](replay.py)

| Case | Lean f1669f74 | Upstream 2b4b49d |
| --- | --- | --- |
| Second NEEDED offset invalid, print only | Writes `libc.so.6\n`, then reports the bad index and exits 1 | Same |
| Same source, also request removal of an unrelated name | Earlier edit preflight fails before printing; destination retains sentinel | Prints the first name, reports bad index; destination retains sentinel |
| Unnamed-section warning, normal destination | Writes file; warning; exit 0. Reopened path is /x | Writes file; warning with different wording; reopened path is /x |
| Publication target is a directory | Fails without the unnamed-section warning | Prints warning and fails |
| Write warning to /dev/full | Exit 1; reopened output has /x | Exit 0; reopened output has /x |
| Successful short listing to /dev/full | Exit 0 | Exit 0 |
| Listing with a 65,536-byte valid dependency name to /dev/full | Exit 1, reports resource exhausted | Exit 0 |

The mixed-command case refuted the initial expectation that any argv containing `--print-needed` must emit the same prefix. It has been retained as a control. The old zero-advance single-path theorem and its source-specific proof receipts remain separate.

For exact replay, use the f1669f74 native executable and its normal Lean project build, the pinned C reference, the 4.29.1 SDK, the original AArch64 system true matching the supplied hash, and Linux /dev/full. The two compressed inputs preserve the exact late-error and unnamed-section bytes.

```sh
gzip -dc bad-second.elf.gz > bad-second.elf
gzip -dc unnamed-section.elf.gz > unnamed-section.elf
LEAN_PATH=PRODUCT/lean/.lake/build/lib/lean SDK429/bin/lean -DwarningAsError=true NeededTrace.lean
python3 replay.py --binary F166_CLI --reference CPP_CLI --ordinary /usr/bin/true \
  --late bad-second.elf --unnamed unnamed-section.elf --out NEW_DIRECTORY
```
