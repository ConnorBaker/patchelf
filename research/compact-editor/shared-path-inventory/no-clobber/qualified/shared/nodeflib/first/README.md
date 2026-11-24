# First NODEFLIB with old sections retained

A lazily bound GNU DSO can resolve zlib through glibc's default directories without having DT_FLAGS_1. Upstream accepts `--no-clobber-old-sections --no-default-lib` on this source. The previous Lean command `5d9fc6f4` refuses. Without the modifier it also refuses a library linked with `--spare-dynamic-tags=0`, where the original NULL consumes the final row. The changed-existing-operand theorem requires an existing FLAGS_1. [Original linked library and fresh processes](packages.py) · [Existing-field theorem](../README.md) · [Upstream operation](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2214-L2252)

The new branch prepends one encoded numeric record when the existing DYNAMIC mover copies the original section. Its new extent holds that record and the complete old bytes, including the terminal operand and any bytes after it. It grows both elected headers by exactly one row and requires equal original DYNAMIC file and memory sizes on this branch. Bare insertion still uses the old in-place candidate when there is room. Existing FLAGS_1 operands keep their prior update and effective-last-row conditions. The ordinary file entry passes the caller's allocation page choice to the mover. [Three-file implementation delta](writer.patch)

| Original GNU DSO, no FLAGS_1 | Previous bare result | Previous flagged result | New result |
| --- | --- | --- | --- |
| Five spare rows | Inserts in original table | Refuses | Bare result byte-identical to previous issue. Flagged result keeps both original DYNAMIC and pool windows |
| Zero spare rows | Refuses | Refuses | Either invocation elects a grown table and changes the live dependency search |

Both layouts were independently linked with and without a prior RUNPATH. The original process opened system zlib 1.3. After a successful first edit, glibc refused the default lookup and used the explicitly supplied private provider. Adding `--print-needed` printed the original dependency and issued the identical file. Repeat preserved both bytes and mtime. Two explicit page sizes also produced working files. An exported word covering the old DT_STRTAB **tag** continued to read 5. A neighboring exported word read the original loader-adjusted **operand**. Its on-disk bytes would stay equal while its runtime value changed after moving the table. That edit refused and kept the destination sentinel. [Results](results.txt) · [Maintained GNU provider test](test.patch)

## Search-path phases

A subsequent bare `--set-rpath '$ORIGIN/private'` on the flagged output selected the private provider without an environment override in three of four source shapes. The trial kept both original windows on those later outputs. On the fully packed input without a RUNPATH, the separate SET still refused with `no spare DYNAMIC entries`. Upstream accepted the second command and changed the former windows during that unflagged edit.

A single invocation containing SET and NODEFLIB produced the same status, stdout and file in both textual orders for each editor. The path phase runs first. The fully packed source without a prior path refuses at that phase even before the flag is written. The remaining constructive question concerns allocating the rows demanded by the current string-bearing operation, including its pool choice and original-source permissions. Reserving an extra future slot in the flag writer would leave this combined case open. [Actual argument matrix](results.txt) · [Ordinary phase order](../../../../../../../../editor/Main.lean)

## Universal results and limits

`prefixedRead` starts with the actual successful reading of the original stopped sequence and a nonzero, in-width tag and operand. It proves the decoded sequence of `prefixBytes` in both ELF classes and byte orders, including arbitrary ignored original bytes after NULL. Applied to (FLAGS_1, 2048), this derives the numeric meaning of the newly allocated payload. A general changed-file source theorem would also have to derive successful allocation and re-election of the written section and program headers from original resources. The public `noDefaultLib_reads` establishes the final reading on success. The study does not assume its conclusion to claim a new general source implication. [Original-body law](Prefix.lean) · [Registered existing-field file proof](../../../../../../../../editor/proofs/FlagFile.lean)

`previouslySuccessful` proves that for every original, keep mode and requested page, every previously successful numeric edit yields the exact same file on the flag-only trial. Old bare insertion entails the original table-capacity test. `originalMove` gives identical results, including errors, for every previous shared move requesting no prepended rows. Previously refused inputs can report a different failing resource or become productive. Both comparison bodies come from the exact original Git source. [Source equivalence](Comparison.lean.in) · [Exact-source verifier](proofs.py) · [Fresh kernel results](kernel.txt)

## Compared implementations

The flag-only trial `f38f851a` adds seven ordinary Lean lines. On the `2d9239435` public proof graph this gives 4,018 ordinary and **7,213 total Lean lines**, including all 33 registered names (32 distinct statements). The preceding `c653274db` proof graph gives 7,217 total at the same ordinary behavior. Both full graphs passed fresh kernel checking. The C++ adapter, Lake and proof support remain 101, 18 and 119 lines. The optional payload law is 33 lines and the comparison template is 44 lines. The maintained provider test adds 19 net Python lines. [Implementation](writer.patch) · [Focused maintained test](test.patch) · [Selected denominator](../../../../../../../../research/compact-editor/raw-provider/nix-fixup/multiple/README.md)

The separately built joined source `6658adc34985872dab13803bcabe5ce8b6845590` produced native `a26e7d0975e9d561345ae8e84afcd0cadf383669d7f55641f888a0fd65e2809e`. It also changes header-placement admission and deletion. The complete first-flag matrix and maintained provider test had the same outcomes there, including the packed first-path limitation. On eight bare/keep, print/quiet and zero/five-spare shapes, both trials issued byte-identical files on identical inputs. The alternating timing probe uses 15 measured pairs per shape after two warm-ups and includes process startup, reading and writing. These host medians do not determine an all-input performance bound. The universal allocator equality above pertains to the isolated flag trial. [Joined package outcomes](joined.txt) · [Paired timings and output](paired.txt) · [Paired driver](paired.py)

Apply both patches to a private checkout of `2d92394358b74d9a283dea726c49413d6d17e7d1`. Rebuild the ordinary library and proofs with the pinned Lean SDK and Batteries. The native tests use a GNU/Linux AArch64 host with system zlib and GNU cc/ld.bfd.

```sh
git apply /path/to/first/writer.patch /path/to/first/test.patch
cd editor
lake build patchelf Editor.DynamicPrefixProof
./proofs/check
python3 -B /path/to/first/proofs.py "$PWD"
python3 -B /path/to/first/packages.py /path/to/selected/patchelf "$PWD/.lake/build/bin/patchelf" /path/to/upstream/patchelf
python3 -B /path/to/first/paired.py "$PWD/.lake/build/bin/patchelf" /path/to/joined/patchelf
```

The joined allocator changes the domain of actual table moves. Every previously successful flag edit still yields exactly the same output on the joined editor: its successful old writer either updated the existing FLAGS_1 or had a spare row. Neither branch calls the allocator. Run [proofs.py](proofs.py) on the built `6658adc34` editor to check the old-source implication against that native’s Lean source. The unchanged-allocator `originalMove` equation is checked only on the isolated source. [Fresh kernel](joined-kernel.txt)
