# Can a fitting-path construction replace the ordinary assignment?

A changed path can have a nonempty retirement assignment while its first-choice index is unusable. The two GNU sources differ in which byte a live object reads. Preserving the first path character allows the direct edit. Preserving the first directory character still permits SET, but its RUNPATH index changes from 37 to 68, its DT_STRTAB from 536 to 796 and its DT_STRSZ from 68 to 80. Both files are 68,208 bytes. The original provider returns 17 and the moved provider returns 29. The subscriber still reads 111. These existing observations require a different realization in the latter case. [Two ordinary inputs and independent readings](replay.py)

The comparison runs three binaries at the actual file entry.

| Assignment policy | First character retained | Directory character retained |
| --- | --- | --- |
| Existing StateT assignment | Direct write, status 0 | New index and location, status 0 |
| Return refilled pool and no word writes whenever retirement is nonempty | Same direct write | Final role check refuses, status 1, sentinel intact |
| Use refilled pool and no word writes only when every original field can stay | Same direct write | Original assignment wins, byte-identical output |

A request containing the non-UTF-8 directory byte 0xff resolves a real provider on all three binaries, using the original index. Printing the original path leaves each result and published file identical at every tested policy, including the refused pair. The qualified file theorem covers UTF-8 text. The generic assignment equality below includes arbitrary byte strings. [Replay and raw argv case](replay.py)

The guarded implementation calls the original retirement and derives a candidate string pool. It can return that pool with zero index assignments if all roles remain identical, and every changed reference is a RUNPATH whose encoded field still fits and already points into that pool at the requested spelling. When this fails the original StateT loop chooses an existing spelling or appends, computes changed indices/tags and invokes placement and final re-election. This adds seven executable lines and a second pass over reference records on the relevant edits. It deletes zero lines from the original chooser. The existing generic `StringPool.internAt` already tries the original index before searching on ordinary SET. The guarded action still uses the same post-write checks on every path. [Actual normal-command change](preferred.patch) · [Original string choices](../../../../../../../../../editor/Editor/StringPool.lean)

The candidate proves the same `Fit.Published` result on the **identical** 171-line `Fit.qualify` source and input conditions. The shorter proof derives the new guard from the earlier role, spelling and width conditions. The ordinary command consumes this guard directly, replacing the previous proof of the assignment fold on the fitting domain. An additional theorem proves the guarded choice and the existing `assign` have equal `Except` results for every input pool, reference roster, transformation function, format, retention flag and retirement list. This is the complete expression changed in the ordinary realizer. All surrounding calls, including the existing fallback and error handling, are identical. [Original conditions imply the shortcut](FittingGuard.lean) · [Rebound file constructor](certificate.patch) · [All-input equality](Agreement.lean)

| Measured scope | Earlier query | Guarded query |
| --- | ---: | ---: |
| Ordinary command | 3,832 | 3,839 |
| Earlier 24-root source union plus identical source-to-publication endpoint | 5,763 | 5,744 |
| Including the explicit proof of agreement with the previous assignment for every input | 5,763 | 5,809 |

The nine guarded proof clients cost 703 lines. The 52-line fitting assignment proof is replaced by a 25-line guard implication, with a one-line net change to the remaining proof imports and adapters. The 65-line all-input agreement proof is a separate mechanism comparison. It brings no new package success. The prior command’s certificate has the same inputs, prediction and process effects. None of these measurements proves a minimum possible source size. The seven added ordinary lines duplicate original-index selection and still require all fallback code. The guarded version remains an experiment. [Matched earlier accounting](../whole-review/README.md) · [General precursor and source domain](../README.md)

Run `python3 -B replay.py` with the configured Lean 4.36.0-rc2 and GNU AArch64 host. It reconstructs the three actual commands, checks their native SHA-256 values, rebuilds the guarded proof from original sources, invokes the fresh Lean kernel and exercises the real packages. The guarded product's existing 24-root target and its research endpoint each have a fresh kernel check. Existing full upstream receipts belong to the ancestor query command. The guarded comparison has its own command discriminators and all-input assignment theorem. [Reproduction](replay.py)
