# What the registered dependency edit observes

The package subscribes to a symbol-table occurrence using its original table and row. At that occurrence the reader returns the section-backed bytes, when present, and the loaded bytes for each admitted page size, in Linux-main and glibc-opened role order. Each file supplies its own section and load coordinates. The executable reader currently requires contiguous file backing for each mapped interval and uses the existing whole-object roster. A zero-filled object with no mapped file origin is outside this reader's domain. Symbol names below identify the test objects externally. The programmatic subscription itself uses ordinals. A caller asking for a stable name, symbol resolution, or a process's post-relocation contents needs its corresponding observation. [Executable reader](PackageObjectReads.lean) · [Package fixture and source word offers](../README.md)

The two originally declared one-byte objects both read 200. Row 47 reads the path field. Row 50 reads the dependency field. Both the runtime string pool and the section-linked pool have a spelling at 224. In the first file they also have one at 456. The low byte of 224 is 224. The low byte of 456 is 200. The command can therefore compute which encoding meets the subscribed values before editing. Reversing the subscription order or repeating a subscription gives the same output bytes on these files. [File command and hashes](selective.log)

| Original subscription | Both spellings available | Only 224 available |
| --- | --- | --- |
| Empty or row 47 | Publishes 224 | Publishes 224 |
| Row 50 or both rows | Publishes 456 | Refuses and leaves the existing destination intact |
| Missing row 999 | Refuses before writing | Refuses before writing |
| Row 50, absent dependency request | Publishes the original bytes | Publishes the original bytes |

The independent driver ran 20 whole-file invocations with freshly generated originals. Its third file appends a binary suffix. The file action restored the suffix on ordinary and enrolled edits, preserved the whole file on identity, and left a seeded destination alone on a missing subscriber. Each published file was reopened, compared byte for byte and run with the relocated provider. The process returns 11. The provider does not read rows 47 or 50, so the driver also reopened those declarations independently. The narrow-file refusal reports a string-table bounds error from the unsuccessful fallback. [Replay](selective.py) · [Named readback](../upstream.py)

The first file proof asked the caller to supply old and proposed numeric indices and checks that every permitted original spelling has the proposed encoding. With just row 47 enrolled on the file with two spellings, the command picks 224. The source qualifier refuses both proposals, 224 and 456, as ambiguous. On the file with only 224, the same row-47 qualifier succeeds at 224. With row 50 on the two-spelling file it succeeds at 456. The actual operation chooses a permitted code from the original input. The selected successor derives the least permitted index from the original spellings and subscribes to the same file action in each of these cases. [Selected theorem](source-proof/ordered-choices/README.md) [Offer test in the source qualifier](source-proof/SourceFile.lean) · [Public results](selective.log)

## Challenging the reading

Moving the program header table from 64 to 8192 preserves the two local object declarations and their interpreted values. The runnable GNU package admits 4, 8, 16, 32 and 64 KiB pages. Both loader roles re-elect the new program-table origin at every page size. The preliminary reader compared origins and rejected value equality. The corrected reader accepts equality on this pair. The file change also updates the first LOAD's declared extent and the explicit PT_PHDR record to back the new table. The same package provider ran on both files. [File construction](program-origin-control.py) · [Lean equality check](OriginReading.lean)

The reverse test holds all five original object storage ranges fixed and moves the referent of row 50 by one byte. Fresh lookup reads 1 in place of 200. Cache removal supplies an independent identity test. Removing an early cache section renumbers the table to 24 and the defining section to 19. The registered command currently declines both tested cache removals, including the late-cache case where the table stays at 25. Both refusals preserve the output sentinel. This bounds the implementation's coverage and identifies a valid remaining case for table transport. [Source and target referents](route-review.md) · [Native cache test](cache-control.md) · [Registered refusals](cache-control.py)

The ordinary parser imposes a third string-table constraint. Give the named `.dynstr` its own mapped storage while holding both requested spellings fixed in their runtime and section-linked pools. Two valid originals then differ in exactly one byte, the declared size of the named table. At size 456 the enrolled command refuses index 456 and preserves the destination. At size 457 it publishes that index, preserves both object bytes and runs the provider. The named table decodes an empty string there while the other two tables decode `libboth.so:x` and `libother.so:x`. Thus the parser requires index membership in its table. Requiring the same spelling in all three would lose this working edit. The original native validator accepts both originals and the published result. The original-source file certificate also distinguishes this one-byte pair, and on size 457 its ordinary file action publishes the same bytes. [Construction, three readers and command](named-bound.py)

With the rebuilt VM product on `LEAN_PATH`, the following commands replay the file subscriptions, table relocation and cache controls. The cache control uses the recorded native archive. The provider control requires the AArch64 loader used by the fixture.

```sh
python3 -B selective.py "$SDK/lean"
python3 -B program-origin-control.py "$SDK/lean"
python3 -B cache-control.py "$SDK/lean"
python3 -B named-bound.py "$SDK/lean"
```

To repeat the last pair with the file proof as well, include the [source proof](source-proof/SourceFile.lean) build directory on `LEAN_PATH` and use `python3 -B named-bound.py "$SDK/lean" source-proof/ProveCase.lean`.
