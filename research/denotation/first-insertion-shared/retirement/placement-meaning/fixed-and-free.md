# Which address can the relocated package observe?

The upstream versioned AArch64 executable has a finalizer pointer at virtual address `0x220930` and its compiled DYNAMIC at `0x220940`. For the first 205-byte RUNPATH, preview `84afd1654` prepends the legacy finalizer at `0x220928` and leaves the old pointer at its original address. Writing eight bytes immediately before the old file position would overwrite the final eight bytes of an executable mapping, `10e22c9120021fd6`. The ordinary command instead backs the expanded array with a separate copy of original file bytes and keeps their virtual addresses. [Original, requested bytes and exact outputs](result.json) · [Replay against the preview Git tree](replay.py)

Can the editor's general allocator supply this placement? We invoked the actual `Dynamic.freshPlace` on the original, separately for the new pointer, the complete array and the entire backed replacement LOAD. Each used the editor's own support and spans, every selectable page size and its default, both read/write policies, both residue policies and both the pointer and original LOAD alignments. Of 144 cases on the official original, 72 supplied a new free address and 72 refused. None supplied the required fixed address. The same test on a second runnable application also had no fixed-address result. This comparison tests the existing allocator with its supported parameters. [Lean probe](Placement.lean) · [All offers and outcomes](result.json)

## Does the application care?

A linked application defines a named function-pointer object in `.fini_array` and finds the active entry containing that function from `AT_PHDR` and `PT_DYNAMIC`. It also compares the active DYNAMIC address to its compiled `_DYNAMIC`. The source and the ordinary first-RUNPATH output return 42 from their exported function, agree on the object address and exit zero. To vary only the finalizer storage choice, we placed the same complete emitted array with `freshPlace` and updated both the active tag and section. The same target still runs and the same DYNAMIC remains live. The program exits 71 because the active slot and its named object now have different addresses. Skipping that check alone restores exit zero on the same file. [Linked reader](named.c) · [Changed placement](Placement.lean) · [Process receipts](result.json)

A separately loaded reader checks the active and original finalizer slots, debugger pointer and all 1,288 bytes of the official executable's zero tail at `0x220af8`. Original, ordinary and freely relocated array cases all retain that zero tail. Extending the original LOAD's file size to its memory size without changing the file contents turns 354 of those bytes nonzero while the app still prints 42. The copied page must end its file backing independently of the memory limit. [Reader](observe.c) · [Controlled header edit and observation](replay.py)

## Can either construction retire?

| Runnable case | Normal preview | Disable general fresh placement | Disable callback fallback |
| --- | --- | --- | --- |
| First RUNPATH, official and named programs | Published | Identical published files | Refused |
| GNU PIE, 426-byte interpreter pathname | Published, two LOADs | Identical published file | Identical published file |
| Same PIE, 2,426-byte equivalent pathname | Published, three LOADs | Refused | Identical published file |

Both interpreter paths name the same real loader. The shorter path stays in the old mapping. The longer one moves the program directory from file offset 64 to 196,608 and publishes a third LOAD. Both published files run the package. Removing either complete construction loses a successful ordinary operation. The matched preview still costs 4,321 ordinary Lean lines / 238,574 bytes, 3,851 additional checked proof lines / 228,775 bytes and 189 adapter lines / 7,269 bytes, totalling **8,361 lines / 474,618 bytes**. A scheme that holds subscriber addresses fixed while placing separately movable objects freely remains a distinct candidate. [Instrumented full-command ablations and closure accounting](replay.py) · [Native hashes and outputs](result.json) · [Split-payload experiment](split-payload/)

Run `python3 -B replay.py > received.json` and compare it with `result.json`. The replay builds the normal entry, freshly checks its registered proofs, links both package sources, obtains the placements from Lean, runs the processes and rebuilds both ablated executables.
