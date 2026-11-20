# A watched cache word across typed RUNPATH growth

A single dependent computation takes source bytes, a cache policy, a new path, a virtual address for a four-byte application read and two Nix store hash parts. On success it returns the file computed by the real ELF64 typed path setter after the selected cache preparation. On the supplied AArch64 DSO the old 45-byte RUNPATH becomes a 91-byte RUNPATH containing the live store path twice.

| Cache preparation | Final SHA-256 prefix | Final mapped NOTE policy |
|---|---|---|
| Change the owner and clear the descriptor | b78a4a4e | Retain the record with owner XixOS |
| Withdraw PT_NOTE and clear the descriptor | 30fbe195 | Remove the selected cache from the mapped groups |
| Also reclassify SHT_NOTE as PROGBITS | 6015aa8d | Remove the selected cache from the mapped groups |

The qualifier reads the original ELF, requires the obsolete 32-byte key to occur only inside the elected cache descriptor, and elects the watched VA under the supported page mappings. All three modes currently use the original owner-edit qualifier to establish shared-read and key-ownership conditions. The withdrawal modes also license their own program-header, optional section-header and descriptor assignments. They reject withdrawal of a segment that advertises another record. After the assignments the qualifier parses the computed intermediate bytes and evaluates the actual typed source adapter, path-slot selection and layout. It uses the planned headers, program fields and section contents to certify final observations.

* The prepared file's actual replacePathRowsBytes returns the encoding of the selected placed ELF. The actual flagPathResult has the same value for its prepared state with the matching parse and no pending note action.
* Every acquired original linked and mapped role supplies the same ordered nonpath rows. The final linked pool and DYNAMIC windows decode to those rows and the requested RUNPATH. The paired mapped election establishes the corresponding runtime readings.
* The original application read succeeds. Apps.observe reacquires the same readings from the final encoded file. The original, prepared and final mapped NOTE groups obey the selected policy. A fresh successful parse of the encoding supplies the actual ELF passed to ResolutionCache.cacheOwner, which returns none.
* The actual 32-byte reference query for the live hash succeeds on the final encoding. The old hash occurs nowhere in that encoding. The fast proof uses one absent byte across the typed chunks. When that fails, the source schedule checks the intervals and the 31-byte word boundaries.
* Theorems deactivate_read and withdraw_read turn a successful original resource acquisition into the actual pure selection and corresponding IO.FS.writeBinFile action. PublishMain reads the input and calls that writer only after qualification. The filesystem write can itself report an OS error.

The covered file command is the research publisher in this directory. The ordinary setter is used at the prepared path stage. The full ordinary CLI on the raw cached original has a separate contract. Legacy retainedNotes is likewise a separate observation. It distinguishes the owner-edit output from the two withdrawal outputs. The byte-identical withdrawal outputs have separate native executions and actual Nix reference scans in 2ab2cd3e. The watched loader function returned 1671982262, and the selected provider returned 42.

## Verification

Use Lean 4.29.1, the exact bound acf1bb01 compiled production libraries and the Cli checkout. The manifest binds Git source blobs, all selected imported module facets, direct dependencies and SDK compiler/checker hashes. The bundled archive contains the exact 46 research sources including earlier research commits which can be absent from an audit checkout. The eight new or ported sources also appear in source/. The compressed original is the exact watched DSO from the exported-word controls.

    python3 replay.py --sdk "$LEAN_SDK" --repo "$GIT_CHECKOUT" --product-lib "$VERIFIED_LEAN_LIBRARY" --cli "$LEAN_CLI_CHECKOUT" --work "$NEW_DIRECTORY"

The replay restores the exact source graph, compiles all research modules with warnings as errors, checks the upper roots with leanchecker, and compares fifteen complete command receipts. Six writes succeed. An unrelated extra ASCII 7 defeats the single-byte shortcut and still permits every policy. A second original obsolete key, reintroduction of the obsolete key by the requested path, and an unmapped application VA each refuse in all three modes. All nine refusals preserve the existing destination.

The runnable root imports 107 product modules (32,208 physical lines), two external Cli modules (1,778) and 46 research modules (2,490), totaling 155 and 36,476. The theorem-only withdrawal root saves the eight-line driver. cost.json reports module count, physical lines and nonblank lines in that order. Production code and suites were inherited from their recorded build.

Root rebuilt the complete bound research graph and verified the input and output hashes for all fifteen controls. The two withdrawal modes have distinct output bytes. Each matches its own recorded result. `withdraw_read` assumes success of `withdraw`, including `finish` on the prepared file and the checks on the placed ELF. Deriving that success from original single-record ownership and byte permissions remains open. [Independent receipt](root-replay.json) · [Staged checks](source/WatchedResult.lean) · [Actual publication theorem](source/WatchedWithdraw.lean)
