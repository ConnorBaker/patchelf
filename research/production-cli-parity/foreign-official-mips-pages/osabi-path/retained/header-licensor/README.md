# One original header permission for grouped OS ABI and path SET

On the 391 grouped MIPS proof, the former `resource` checks the identity prefix, program headers and section headers independently. Its separate `permitted` checks excluded file owners even when byte 7 already equals the requested OS ABI. The ordinary setter immediately returns its input in that case.

`SinglePermit.byteLicense` proves the actual `StoredNeeded.Licensed` predicate for the singleton assignment to byte 7. A bounded source read is preserved whenever it excludes that byte or the requested byte already agrees. The result includes the assignment's own complete bounds and byte formation. The prefix `[0,7)` always excludes the write. The original parsed header supplies the write and table bounds for both ELF classes. On a changed byte, the existing setter's PHT and SHT exclusions supply the two other permissions. On identity, the same byte agreement supplies both even when a table spans byte 7.

The alternative runs that single source decision and returns the historical `Resource` together with a proof of the actual header setter result. This preserves downstream view, enrolled metadata and relocation proofs. `OsAbiCheck.SinglePermit.included` proves that original success of both old stages implies success of the new acquisition on all inputs. Fully changed source qualification, output observation and IO still use the ordinary grouped caller. This trial touches only executable research qualification.

| Original, byte 7 = 0 | Request | Old resource | Old permission | New resource | Final Main for either path mode |
| --- | --- | --- | --- | --- | --- |
| Ordinary MIPS package | 0 or 3 | accepts | accepts | accepts | writes |
| Declared one-byte section at file 7 | 0 | accepts | refuses | accepts | writes |
| Same section | 3 | accepts | refuses | refuses | physical owner conflict |
| PHT or SHT extends across file 7 | 0 | accepts | refuses | accepts | later PHT or section-name diagnostic |
| Same table overlap | 3 | refuses | unreached | refuses | physical owner conflict |

Only the section-identity row enlarges the complete grouped qualifier in this sample. The real package's empty, nonallocated .mdebug.abi32 section was given size one and file offset seven. The new source proof produces the exact bytes written by the existing 391 Main. Default mode changes only byte 556 (digest `6eb0e9ad…`); forced mode leaves all 71,420 input bytes intact (`c6c13437…`). PHT and SHT controls expose different later failures. Changed overlapping tables give different old versus new source diagnostic text. The actual CLI's failure and sentinel are unaffected by this isolated proof change.

## Cost and decision

The matched caller swaps the 23-line HeaderPermit for 45-line SinglePermit, then replaces two grouped acquisition lines by one. Both leaves import precisely the same shared HeaderResource. All other imports and the rest of GroupSource are unchanged. The resulting imported source grows by **21 physical and 20 nonblank lines**, with the same module count. The historical proof and comparator remain separately retained. The optional all-input inclusion proof is another 34 physical lines. The proof fields of the original Resource are already erased. An additional compiled 53-line version represents admission as a subtype of the original header with one proposition and reconstructs the legacy proofs at the consumer; this adds eight lines and removes no additional runtime data.

One ABBA interpreter timing on the ordinary input alternated ABI 0/3 for 1,000 complete header admissions per sample. Old times were 4,516 and 4,521 ms; new times were 2,905 and 2,906 ms. All 4,000 returned success. These are timings of the header qualifier only. The production editor is unchanged. The useful gain here is the new section-identity source qualification and fewer executed checks, with a measured proof-source cost.

Run `python3 replay.py /path/to/lean /path/to/GroupSource.lean /group/roles:/group/cache:/group/header:/group/mode:/product` against the bound 391 proof graph; add `--timing` to time that host. Replay compiles and kernel-checks the isolated leaves. It generates the matched complete caller by substituting the entry acquisition only and also compiles the old-result-type bridge for direct comparison. It runs 16 literal Main commands and verifies all six qualified buffers (four historical successes and two new admissions) against bytes actually written. The two single-table inputs need no loader execution for these parser and qualification controls.
