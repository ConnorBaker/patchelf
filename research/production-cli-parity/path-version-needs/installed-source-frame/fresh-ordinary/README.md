# Source qualification for the ordinary Nix path writer

The installed Nix executable and libnixstore both accept fitting replacement paths absent from their original string pools. The executable's request has 703 bytes and the library's has 537. Their ordinary byte writer appends a spelling and rehomes the pool. In both cases, the actual native `--set-rpath … --output …` command, its preferred checked candidate, and the pure single-path writer produced identical complete bytes. The executable grew from 8,288,104 to 8,524,056 bytes and the library from 10,939,616 to 11,354,912. [8d12764b byte comparison](evidence/pure-comparison.json) · [5ca0542c native command and byte comparison](evidence/5ca0542c-trace.json)

## What the theorem reaches

`FreshPath.original` takes only original bytes, a UTF-8 request and ordinary CLI options. A successful source qualification proves success of the actual `flagPathResult` for a state holding those original parsed bytes with no pending note recovery. Its proof identifies the actual `replacePathRowsBytes` output. It establishes three emitted-file observations.

- The product parser reopens the complete emitted file and returns a valid `ParsedElf`. Its elected DYNAMIC and named string pool resolve the requested path tag and text, with the registered nonpath string tags retaining ordered values and multiplicity.
- The physical DYNAMIC contents reached via the proposed linked table give the same requested and retained string observation under the product's first-terminator reader. The emitted pool also reads the new spelling at the original pool size.
- Each original and emitted AArch64 runtime role independently elects its program-header, DYNAMIC and string-pool mapping. Every role decodes the same ordered nonpath tag/value sequence as the original linked declaration, preserving duplicates. Each emitted role also returns exactly one requested path tag (15 for forced RPATH or 29 for RUNPATH), its requested bytes and the same bytes from the print-path projection. The actual fitting requests exercise RUNPATH. The main and opened-object selectors together give ten role observations per file across five page sizes. [Paired role certificate](proof/PlacedQualify.lean)

The qualifier tests the original path owner, reads the original table and pool, and determines which branch of the existing typed operation applies. It uses the production layout functions on the proposed typed objects. The geometry checks require bounded, coherent headers and noninterfering writes. It checks the intended row projections against proposed scalar and string contents before serialization. The proof then recovers emitted bytes from writer laws, derives the actual target parse and transports the mapped reads. A target parse, final candidate check or filesystem success is never an applicability input. [Joined source certificate](proof/FreshFile.lean) · [Typed operation equation](proof/FreshTyped.lean) · [Real parser law](proof/MovedParse.lean)

The exact branch distinction matters. The ordinary writer requires the original pool to be nonempty, exclusive overwrite to be unavailable and its own `findOffsetOf` to miss. On these Nix files the version-need heads and auxiliaries occupy separate groups. The conservative exclusive writer expects each group's auxiliaries immediately after its head. The older bounded spelling planner also refuses the large original pools. Both genuine requests lack even a suffix spelling. The 62-byte positive control exposes a difference between two source searches. An original path component can be a suffix for the stored-index candidate while the ordinary typed search still takes append. Each full unchanged original path is separately refused by this *changing append qualifier*. [Earlier stored proof](../ordinary8d/README.md) · [Branch trace](evidence/receipt.json)

## Consumer and layout limits

For the executable, the file offset and VA of the new pool are both 8,323,804. For the library, the file offset is 10,945,128 and the VA is 5,309,032. The new PHT offsets are 8,323,072 and 10,944,512 respectively. The unchanged 8d inputs and exact requests distinguish re-election from substituting either the old pool origin or the new file offset for the new VA.

Every previously successful indexed lookup is preserved by append. This describes the grow-and-copy realization. A caller that wants Nix to drop an obsolete store reference has a different observable. The Nix scanner keeps the omitted dependency on eight 8d cases, even as the genuine provider and the reopened path change. Upstream removes it. The in-place comparison separately satisfies the file-byte license and matches the C++ fitting results; neither file equality nor garbage elimination follows from the append theorem. The independent scanner, native executions and suffix-owner controls are recorded at `ac948de2:research/production-cli-parity/installed-nix-version-needs/new-spelling/README.md`. [General pool lemma](proof/FreshPool.lean)

The frozen Nix traces also check the complete registered symbol-name, policy, import/version, object and relocation observations on the actual outputs. Those reads have finite evidence here. Source-qualified preservation of every one of them, final cleanup, publication and general provider resolution are further obligations. In particular this result does not transfer the stored-route proof that an arbitrary failed preferred candidate can still succeed through a stored fallback. The observed source has no stored copy of either fitting request.

## Verification and cost

On each product revision the source qualifier admitted six of eight original/request pairs. Both files admitted the fitting request, the growing request and the old 62-byte component. Both rejected the unchanged full path at the existing-spelling check. The two runs used the same original digests and request files. [5ca0542c source cases](evidence/5ca0542c-summary.json) · [8d12764b source cases](evidence/8d12764b-summary.json)

| Proof import cone | Research modules | Research lines (physical / nonblank) | Product modules | Product lines (physical / nonblank) |
| --- | ---: | ---: | ---: | ---: |
| 5ca0542c · FreshFile | 19 | 1,249 / 1,147 | 106 | 31,757 / 28,586 |
| 5ca0542c · Use | 20 | 1,258 / 1,155 | 106 | 31,757 / 28,586 |
| 8d12764b · FreshFile | 19 | 1,249 / 1,147 | 107 | 31,909 / 28,722 |
| 8d12764b · Use | 20 | 1,258 / 1,155 | 107 | 31,909 / 28,722 |

Each driver additionally imports two external CLI modules totaling 1,778 physical and 1,604 nonblank lines. Each final replay compiled and kernel-checked the three changed leaves (`PlacedQualify`, `FreshFile` and `Use`) with Lean 4.29.1, warnings as errors and a 200,000-heartbeat limit. It reused 17 previously checked research leaves after verifying their source and imported artifact hashes. The compiler receipts cover 1,764 product dependency bindings on 5ca0542c and 1,788 on 8d12764b. [5ca0542c bindings](evidence/5ca0542c-bindings.json.gz) · [8d12764b bindings](evidence/8d12764b-bindings.json.gz)

## Replay

Run `python3 replay.py --sdk SDK --product PRODUCT_LEAN_DIR --out NEW_DIRECTORY --cli ORIGINAL_NIX --lib ORIGINAL_LIBNIXSTORE` with Lean 4.29.1 and a built pinned 5ca0542c or 8d12764b checkout. The replay checks the two original file digests, compiles the complete local proof overlay, kernel-replays its leaves, and runs source qualification on both originals with fitting, growing, existing full-path and suffix requests. The product modules are reused from that single frozen build. SDK implementation code is outside project-source counts.

For the ordinary native comparison, run `python3 trace.py` with the same arguments and `--editor FROZEN_BINARY`. This exercises the byte function, preferred checked operation and actual executable in separate outputs and checks that the original inputs retain their hashes. [Native comparison harness](trace.py) · [Request bytes](requests)
