# Stored RUNPATH insertion, reopened removal and the native search on 9796eb3d

In an AArch64 apt process, setting RUNPATH to the existing spelling `libc.so.6` makes glibc load `libc.so.6/libapt-private.so.0.0` relative to the working directory. A three-byte version change in that provider makes the edited apt print **9.7.6**. The original, removed and twice-removed executables print **2.8.4** from the system provider. All four exit zero. With an original unmarked provider in the same directory all four print 2.8.4, while glibc's initialization trace still distinguishes the provider chosen by the edited program. The command producer is `9796eb3df7ea874e93b056363d0a923040bc7790`, executable SHA-256 `28cb0ca5fd6a68f67b38cd331443615b4d7b774a1bdf6afa513061404d9a5fb4`. [Both provider worlds, filenames and executable hashes](evidence/choices.json) · [Reproducer](provider.py)

## Source-only theorem

`StoredRunpath.original_records` accepts the production stored-slot `Source` plus successful source qualification for the registered runtime relocation records. For arbitrary page and keep options, it proves that the same actual setter output has all the following properties.

- `setClassPath src text false none page keepOld` returns the middle file. The production observer independently reads the original and middle. It obtains the original ordered string references with exactly one final `(DT_RUNPATH,text)` added, and the same array of optional dynamic-symbol names. The common split observer reports the requested path and preserves all ordered nonpath references.
- `retainRuntimeRelocations src middle` succeeds. The qualifier inspects the original DYNAMIC coordinates, proposed scalar assignments, registered relocation records and their source support.
- A new invocation of `removePreferred middle` returns a file whose ordered references and registered symbol names equal the original's. Running `removePreferred` again returns those same removed bytes. The round-trip and name result alone follows from the original setter `Source` without the relocation qualifier. [Combined theorem](source/PathSequenceRecords.lean) · [Original-source implication](source/OriginalMeaning.lean) · [Relocation source qualifier](source/PathScalarRecords.lean)

The reader requires ELF64 little-endian AArch64 ET_DYN, uniquely mapped PT_DYNAMIC agreeing with its linked section, matching runtime and linked string pools, and a numerically selected DYNSYM of matching size, stride and pool link. It distinguishes a zero symbol-name index from a nonzero index denoting an empty name. The setter requires an absent path, a nonempty NUL-free spelling already in the source pool, a spare DYNAMIC slot, a following terminator and licensed assignments. The additional scalar qualifier covers direct-mapped, single nonempty DYNAMIC. The guarantee for runtime relocations relates the source and the inserted middle. Dynamic symbol values, arbitrary export/version bindings, all native loaders and arbitrary successful command publication lie beyond this scope.

## Source and ordinary-command controls

| Original file | Setter source | Relocation source | Ordinary set | Native original / edited |
|---|---|---|---|---|
| Opaque stored-index read | accepts | accepts | succeeds | 0 / 0 |
| Header-identification alias | accepts | accepts | succeeds | 0 / 0 |
| Different original value at overlapped index | refuses | refuses | refuses | 0 / no output |
| Original debug section overlaps rodata | accepts | accepts | refuses | 0 / no output |
| Debug section starts at 65007 | accepts | accepts | refuses | 0 / no output |
| Debug section starts at 65008 | accepts | accepts | succeeds | 0 / 0 |
| Relocation overlaps rewritten row | accepts | refuses | refuses | signal 11 / no output |
| Relocation starts in following row | accepts | accepts | succeeds | signal 11 / signal 11 |
| Duplicate interpreter section | accepts | accepts | refuses | 0 / no output |
| Incongruent empty LOAD | accepts | accepts | refuses | 0 / no output |

The nine successful pure sequences were written to disk, reopened and checked. Each starts with six string references and ends insertion with seven. All 55 dynamic-symbol name entries, including 52 nonzero indices, agree on original, middle and removed files. The four successful ordinary insertions had the exact pure middle bytes. Ordinary removal and its repetition produced the exact pure removed bytes. Six refused commands preserved their existing destinations. The synthetic relocation pair exercises the publication gate and faults on both original inputs. The 65007/65008 pair has two working original native processes. At 65007 the extra decoded DYNAMIC row crosses into the neighboring section by one byte. The normal fallback reports a missing named string table. All original and resulting digests, exact diagnostics, validator readings, process statuses and permissions are in the [ten-case receipt](evidence/receipt.json). The exact source edits reproduce all ten fixtures from one pinned distribution apt. [Fixture deltas](fixtures.json)

For the sentinel controls the destination already exists without execute permission. The recorded byte comparisons precede a chmod to 0755 for native execution. The first run attempted to execute the middle before adjusting that mode and failed with EACCES. A fresh directory and explicit permission handling produced the complete receipt. The native calls run on an AArch64 Linux kernel using the host glibc.

## Rebinding and cost

The sequence starts from the original-source geometry and the shared-removal adaptation in the published 5df study. Two further changes connect the actual 9796 reader. `SequenceMeaning` imports the shared public path result. `Structural.protected_by_set` unfolds the new `View.compactionReads` to show that every span the remover protects is covered by the setter. The first unmodified containment proof failed on that new helper. The published scalar path relocation branch is rebound in its own namespace. It uses the selected common projection/field readers, the shared `planned_extents` theorem and the source-based mapper. The path does not require a SONAME action witness. The 84-line scalar adapter includes the private planned-read proof needed for its independently encoded tag/value writes. The public relocation endpoint takes 25 lines.

| Actual compiler-selected root | Research files / physical lines | Production files / physical lines | Whole physical |
|---|---:|---:|---:|
| Original-source round trip | 19 / 737 | 36 / 10,147 | 10,884 |
| Stored path and runtime relocation qualification | 15 / 1,038 | 34 / 9,772 | 10,810 |
| Combined original_records | 30 / 1,657 | 37 / 10,218 | 11,875 |

The two constituent cones together use 66 modules. The 19-line combined theorem adds one module and identifies the middle file by the deterministic result of the same setter. The combined cone has 907 transitive import bindings. Two additional literal qualification drivers bring the cross-root union to 69 modules (11,984 physical lines). Those totals exclude the CLI subtree, the SDK and IO drivers. The actual ordinary command is exercised separately using the pinned production binary. The compiler census includes complete shared modules and records direct dependencies, source and artifact hashes. [Module ledger](evidence/bindings.json.gz) · [Costs per endpoint](evidence/costs.json) · [Shared and added records](evidence/recheck.json)

## Portable replay

Use a built 9796 production checkout, the matching prepared shared proof stage from the parent packet, the pinned Lean 4.29.1 SDK, distribution apt SHA-256 `83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01`, and `libapt-private.so.0.0` SHA-256 `2b7844823f2efd1e4bac6fe66d009bd6ecd1b0046b3278ad4ce41938dc28cea2`. An AArch64 Linux/glibc environment with the matching apt runtime dependencies is required for the native comparison. Point `--shared-stage` at the source directory containing the parent's `olean/` subdirectory.

```sh
python3 replay.py --production "$prod" --shared-stage "$stage" --sdk "$sdk" \
  --apt /usr/bin/apt --provider /lib/aarch64-linux-gnu/libapt-private.so.0.0 \
  --out "$new_directory"
```

The replay rebuilds 20 overlay modules, kernel-replays each, checks the compiler ledger and reconstructs the ten original inputs. It invokes separate ordinary processes, examines successful returned files, and runs the marked and unmarked provider comparisons. Two independent output directories reproduced the same 69 source/artifact/import records, all ten case receipts and both provider worlds. [Kernel replay](evidence/kernel.log)

On the independent header-ident alias source (SHA-256 `542314488f43901342c49281f2381297cf829ed63296c0653f24141811100423`), root issued the three ordinary edit commands in separate 9796eb3d processes, then ran the four resulting stages in both provider worlds. Only the inserted file selected the relative provider. Both removals restored the original byte digest. [Eight independent native observations](evidence/root-header-ident-provider.json).
