# Cost of collecting object support in the unowned EOF suffix

The 3e ordinary forced RPATH command succeeds throughout this bounded case 77 trial. Adding 1 MiB of zero bytes to the original increases median process time from 37.8 to 88.3 ms. Both activated readings remain correct. The selected file-backed executable returns 53 and loading the same file as a DSO reads zero at the exported object. Each process had a three-second limit. The measured cost does not justify adding a new placement policy to the next normal native build.

## Where the extra work happens

Product `3e473afcfd361dc43eea17ae489b2db0a63924bc` calls `placedPathPool` on the original. It passes the suffix elected by `FileTrailer.split` to `objectProtectionAt`. That reader acquires the section and runtime declared objects once for each applicable role and calls `mappedObjectReads`. For this source the ELF wire owners end at 1424, and the actual table and NOTE end returned by `noteReadEnd` is within that boundary. The base file is 2,049 bytes. Extending EOF preserves the file byte at offset 2048. All ten original roles continue to demand the same lists. Five roles protect exactly that byte and five return the empty list.

| Bytes appended | Old loop visits over ten roles | Native FORCE median, ms | Native print median, ms | Original helper VM, ms | Hull helper VM, ms |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 6,250 | 37.85 | 32.59 | 6.46 | 0.186 |
| 2,048 | 26,730 | 42.45 | 33.51 | 29.74 | 0.176 |
| 16,384 | 170,090 | 46.80 | 33.13 | 81.45 | 0.191 |
| 131,072 | 1,316,970 | 51.64 | 22.47 | 451.36 | 0.169 |
| 1,048,576 | 10,492,010 | 88.30 | 22.55 | 2912.11 | 0.093 |

Native medians are from seven repetitions in randomized size order, using verified executable `2c06f848…`, one process per command. Print provides a separate process-level comparison. The helper columns measure the actual per-role original rosters inside Lean 4.29.1's VM and exclude their acquisition. Those wall times are sensitive to host load. A second full native round gave 72.9 ms on the unpadded file and 205.8 ms at 1 MiB. All recorded original and emitted bytes matched on repetition. [First native commands](native.json) · [Interleaved native samples](native-timing.json) · [Actual mapped lists](helper.json)

## Why clipping preserves the whole reader

Each selected file mapping contributes an affine interval of file offsets for the corresponding virtual addresses. Compute the minimum declared object start and maximum exclusive end. Intersect their enclosing interval with the layer's file-mapped region and the requested field. Walking only the resulting half-open range in increasing order keeps the original object membership test. If the object roster is empty the range contributes no observations. Widely separated objects may still leave gaps inside the enclosing interval.

`mapped_eq_hull` proves equality of the complete actual `Except String (List Span)` on all layer, file-size, object and field inputs. It uses the core list minimum/maximum membership lemmas and `Std.Legacy.Range.forIn_eq_forIn_range'`. Every skipped prefix/suffix iteration would have returned the same state. Every retained iteration calls the same `initialOffset` at the same address in the same order. This preserves duplicate span occurrences, ordered overlay visibility and the first error. It also preserves the existing 4096-byte backing-file rule of `initialOffset`. It does not reinterpret that rule as a request's page size or claim that it is the right policy for every loader. The checks cover identical repeated mapping, differing shadow, zero fill, inaccessible shadow, partial final page and mapping beyond that page. [Core range law](Range.lean) · [Whole-reader equality](Exact.lean) · [Six ordered results](controls.txt)

The unscoped comparison `7137b661fcdee98eb46db8da57c171a76408e3a5` adds four shipping lines. It computes extrema even for a one-byte request. On an 8,192-object synthetic roster where the first object satisfies that request, 128 calls take 240–250 ms versus 0.29–2.06 ms before clipping. The input is an independent direct reader exercise. It prevents a general throughput claim. The proof bridge has 111 source lines across Range, Hull, Exact and Binding. The common Hull imports ClassPlacement, whose entire project closure comprises seven modules. Both kernel environments produced exactly the same compiled Hull interface, SHA-256 `e51e5a2c198b022ed3cb593210512119a0a47951bb119e02ce4e80c5ae9a2e36`, with separate bindings to each actual product. [Countercase](Narrow.lean) · [Measurements](narrow.log)

## Scoped ordinary caller

The scoped alternative `3dc5a5ca94fdb82d8dc895a9fe8d9b1e9e516ae8` shares the original scan body and all actual observer acquisition. The ordinary mapped reader supplies its old full scan range. Only terminal pool placement supplies the object hull. No other client scans the roster for extrema. The new path maps object starts and ends to two temporary lists per role, taking linear space and time in the declared roster. Its per-field cost is proportional to the enclosing interval, and the original routine still constructs a singleton span for each contributing byte. The exposed helper definitions add a range-parameterized loop and a callback-parameterized acquisition to the library.

On the same 8,192-object control, warmed generic calls take 0.26–0.51 ms per 128 visits through the two normal VM imports. The whole ordinary VM comparison ran both products twice at each size, checking every emitted byte against the selected native. At 1 MiB, complete ordinary calls took 3.61–3.62 seconds on the original and 0.72–0.73 seconds on the scoped version. At zero added bytes the measured pairs were 1.19/2.31 seconds on the original and 3.19/2.42 on the scoped version, including startup on a loaded host. These are process measurements including VM startup. No scoped native throughput was measured. [Ordinary VM samples](scoped/whole-vm.json) · [Small-field comparison](scoped/NarrowOrdinary.lean)

The scoped source adds 25 and removes seven production lines across three files. The 146-module ordinary Main grows from 34,483 to 34,501 physical lines, with the same 343 distinct direct imports. All 25 affected source modules were rebuilt. The remaining 121 used their by-value direct VM bindings, with their actual Git source and imports verified. Complete shipped Lean source grows from 37,331 to 37,349 physical lines across 158 modules. These are source counts. The unchanged production consumers still call a reader definitionally equal to the recorded incumbent loop. The scoped kernel also proves `protection_exact` for actual acquisition, and `placed_exact` for the complete earlier production placement body, including its fallible layout and file restoration. The replay checks that earlier source body against Git. The scoped proof and its bridge comprise 151 physical research lines across five files, including the copied old placement body used in the end-to-end equality. These lines are outside the shipping count. Independent review kernel-checked the placement theorem. The changed normal source was not promoted. [Scoped product patch](scoped/candidate.patch) · [Acquisition law](scoped/ScopedBinding.lean) · [Ordinary placement law](scoped/PlacedExact.lean)

## Reproduction

Use the Lean 4.29.1 SDK bin directory. The old 3e object is recorded in the adjacent masked-section-layout Git bundle. If a branch-only checkout lacks that commit, fetch that bundle into the checkout first. The eight-module equality replay needs only Git and the SDK. The scoped full Main replay also needs the pinned Cli checkout, or the verified flat 3e VM tier passed via `--lower`. The ordinary activation runs require AArch64 Linux with a compatible glibc. Both runners use disposable directories and read the immutable existing editor archive.

```sh
python3 replay.py "$SDK_BIN" --vm --native "$VERIFIED_3E_ARCHIVE"
python3 scoped/replay.py "$SDK_BIN" --cli "$LEAN_CLI_CHECKOUT" --native "$VERIFIED_3E_ARCHIVE"
```

Add `--repeat` to the first command to repeat the native timing block. It has no effect on proof admission. The whole ordinary native tests apply `--force-rpath --set-rpath '$ORIGIN/../lib/long-directory-name'` to a distinct destination and check the original SHA afterward. The sorted-per-object interval prototype was discarded in favor of the proven hull because the latter preserves traversal order by keeping a subrange of the actual loop.
