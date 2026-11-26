# Original-source certificates on a relocated GNU library

Five linked originals qualified for the dedicated erasure and path certificates. With named-packet retirement, each certified result equaled the ordinary research composition byte for byte. Running the selected executable’s SET on the certified erased file independently produced the same bytes. A sixth library put a foreign record in the same carrier as the cache. The dedicated certificate declined it, but the occurrence-based eraser and ordinary SET produced a working file that retained the foreign record. [Certificate checks](DedicatedPackageCheck.lean) · [Direct erasure](DedicatedRealization.lean) · [Composed path](DedicatedPath.lean)

Each section occurrence is paired with its original section row, and each program occurrence with its own row. Unequal lengths must fail. The executable uses Batteries’ heterogeneous `List.all₂` for both rosters. Its existing `Forall₂` equivalence lets the proof remove the elected pair and retain the order of every other pair. The same upstream Batteries revision already supplies the proof tooling in this checkout. [Source predicates](DedicatedResources.lean) · [Batteries implementation and theorem](https://github.com/leanprover-community/batteries/blob/4af7237d146261353907b06a01b6f3fc06cfa067/Batteries/Data/List/Basic.lean#L373-L413)

For each of the five qualifying originals, a separate witness acquires the original rows, subscribers and byte permissions, then obtains the fitting slot on the exact intermediate. The source theorem predicts every final byte for both retirement requests. The replay compares its prediction to the executed composition. An unchanged spelling and a request for the opposite path mode fall outside this sufficient domain. [Source implication](DedicatedPathSuccess.lean) · [Executable witness](DedicatedPathSuccessCheck.lean)

The original GNU-linked AArch64 DSO had SHA-256 `ba7c5e3c199782bd61deb7c7626473efe2177ae300b9e08cfef662d42ac4eb78`. Pinned C++ BUILD installed an 81-byte descriptor in a 104-byte packet. A separate 36-byte GNU note contains build ID `1395c3affd1196fc0c47955c1021dab3e2c87eca`. The named-copy original moves only the cache section’s file offset, retaining its allocation flag and virtual address. The nominal-copy original moves only the program note’s file offset. Its virtual address still resolves to the original mapped bytes. [Source construction](dedicated-package.py) · [Original library and observers](package-observation.py) · [Independent nominal and mapped readings](nominal-copy.py)

| Source | Source SHA-256 prefix | Dedicated certificate | Erased prefix | Final path-edit prefix | Live NOTE payloads after erasure, in directory order |
| --- | --- | --- | --- | --- | --- |
| Stock pinned BUILD | `31468c71ad52` | yes | `36fa8b413d27` | `2507f86085b2` | GNU 36 |
| Separate named copy | `9fa093dd7b57` | yes | `6139d7b50811` | `1bdc3b5b7829` | GNU 36 |
| Separate nominal copy | `87b43961ba7a` | yes | `967988e68d42` | `ff067ee7af11` | GNU 36 |
| Zero foreign notes | `a8897e44055b` | yes | `f7f134c8b19b` | `539ea945fb03` | empty |
| Two foreign notes | `04059440ad60` | yes | `706a8149eb8c` | `ae0ceee7501a` | PKG 20, GNU 36 |
| Foreign tail in the cache carrier | `7caef8d257c3` | no | `b7ee997a3a9f` | `acc7f641d6be` | PKG 20, GNU 36 |

With two foreign carriers the section reader observes GNU followed by PKG. The program reader observes PKG followed by GNU. On the shared-tail source the surviving PKG record belongs only to the program reader. On the zero-survivor source the GNU declarations were removed before erasure. On every source that declared the build ID, the named and live readers recover its original bytes. The replay compares complete payloads in order. [Ordered readings](dedicated-package.py)

The final path prints as `$ORIGIN/z`. After renaming each installation directory, a fresh process with an empty environment and working directory `/` resolves zlib 1.3.2 to the copy inside the moved directory. The declared data byte stays 42. Withdrawing the private provider switched the observed call on the stock, named-copy and shared-tail cases to system zlib 1.3 at `/lib/aarch64-linux-gnu/libz.so.1`. Every case checks that withdrawing the provider prevents that private resolution. The direct selected SET on each cache-bearing original returned status 1. [Relocation and withdrawal](residual-path.py) · [Six inputs and native entries](dedicated-package.py)

Pinned upstream SET clears the named cache section on all six inputs. On the stock source it also removes the live cache. On the separate named copy, the zero-survivor source and the shared tail, the old cache remains in the live program notes. On the two-survivor original the emitted program order is cache, PKG, GNU. On the separate nominal copy the 104-byte cache program header survives at a virtual address outside every declared LOAD. A provider query still succeeds. The replay checks LOAD coverage before reading any carrier through that address. [Pinned-source comparison](dedicated-package.py) · [Pinned upstream](https://github.com/NixOS/patchelf/tree/2b4b49d36b62690860414dd127f567be4f1f3208)

Two other controls distinguish qualification from available storage. On two deliberately noncanonical section-name tables every original section keeps its spelling. Retiring the cache row writes a zero name index. If that index spells an unrelated word, the certificate succeeds. If it spells `.note.nixos.ldcache`, original occurrence selection and binding succeed and the original write permissions hold. A fresh inspection of the materialized candidate still finds a named section with an unreadable empty packet and no runtime cache. Both the certificate and actual occurrence erasure decline this target. Separately, replacing the 36 GNU bytes with a second complete cache record changes the runtime answer to two descriptors of lengths 81 and 16. [Zero-index control](dedicated-labels.py) · [Permission and fresh-reader checks](DedicatedPackageCheck.lean) · [Second-cache control](DedicatedViewsCheck.lean)

The path reader also depends on section order. On the stock layout, `.dynamic` precedes the cache row and `.dynstr` follows it. Giving string index zero the spelling `.dynamic` leaves the original dynamic section first. Giving it the spelling `.dynstr` makes the retired row the first match for that lookup. The ordinary root reader, the certificate derived from the original directory, and the fitted path operation all distinguish these cases. [First-match controls](DedicatedPathRootsCheck.lean)

From the repository root, run the following command with the pinned Lean SDK on PATH. It compiles the research modules and removes generated packages and probes when finished. This run used pinned C++ executable SHA-256 prefix `dbf608024211` and selected Lean executable prefix `3aff5d75a1a7`. [Replay](dedicated-package.py) · [Upstream build helper](../../theory/tests/needed_version.py)

```sh
python3 -B research/production-resolution-cache/dedicated-package.py /path/to/pinned/patchelf theory/.lake/build/bin/patchelf-theory
```

## Which removed cache bytes still register a Nix reference after SET?

The earlier registration test stopped after erasure and included a foreign note that had to retain the marker. This replay reaches the final `$ORIGIN/z` SET. For each original representation it substitutes the 32-byte hash of an independent Nix input in every physical copy of the active cache packet. RUNPATH still names the original Nix zlib, and all four marked originals call it. Both policies compute the path edit from each source. One clears the named packet. The other clears every distinct backing elected by the named, nominal and mapped readers. [Earlier erasure experiment](residual-file.md) · [Computed path and retirement policy](DedicatedPath.lean) · [Matching originals and actual registrations](residual-nix.py)

| Original | Packet starts | Marker offsets after clearing the named packet | Registered after named retirement | Registered after clearing all elected backings |
| --- | --- | --- | --- | --- |
| Stock | 131072 | none | no | no |
| Separate named copy | 131072, 198444 | 131114 | yes | no |
| Separate nominal copy | 131072, 198444 | 198486 | yes | no |
| Separate nominal copy plus an independent marker at EOF | 131072, 198444 | 198486, 198548 | yes | yes |

The separate named copy leaves the complete original mapped packet under named retirement. The separate nominal copy leaves the complete packet at the former nominal offset. Clearing all elected backings removes both packet copies while preserving the independent marker in the fourth file. Withholding the candidate input from the Nix derivation gives no reference on the same bytes in every case. Nix checks the actual realized file. These registrations concern the isolated marker input. [Isolated store and physical-byte checks](residual-nix.py)

Changing just one surviving hash byte in either of the two detached files also eliminates its admitted reference. Lean compares the complete modeled note state across the eight computed publications and the two one-byte controls. All ten have empty RPATH readings and one `$ORIGIN/z` in each of the three RUNPATH readings. Fresh processes resolve the same relocated zlib 1.3.2 and retain the GNU build ID. This establishes that those observations permit the one-byte changes in these packages. A consumer explicitly reading the earlier packet bytes could distinguish them. [Complete reading comparison](DedicatedPackageCheck.lean) · [Relocation and withdrawal](residual-path.py)

Add `--nix` to the replay command to run this comparison with a temporary local Nix store. [Optional replay](dedicated-package.py)
