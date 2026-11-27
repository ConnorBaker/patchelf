# Which cache does the running loader consume?

The AArch64 loader built with the Nixpkgs resolution-cache patch called zlib **1.3.1** when the mapped descriptor requested it, while the same DSO's RUNPATH still led to **1.3.2**. The host interpreter called 1.3.2 on the identical file. The helper starts a fresh process, calls the dependency through the DSO and reports both the returned version and the provider path from `dladdr`. Both providers are installed Nix libraries. [Reproduction](loader-resolution.py) · [Call helper](../compact-editor/resolution-note/first-build/property-carrier/call.c)

| Change to the shared DSO or invocation | Patched loader | Host interpreter |
| --- | --- | --- |
| Original, all three descriptors name 1.3.2 | 1.3.2 | 1.3.2 |
| Named section alone names 1.3.1 | 1.3.2 | 1.3.2 |
| Nominal PT_NOTE file bytes alone name 1.3.1 | 1.3.2 | 1.3.2 |
| Mapped PT_NOTE bytes alone name 1.3.1 | **1.3.1** | 1.3.2 |
| Mapped bytes name a missing file | 1.3.2 after trying the cached path | 1.3.2 |
| Mapped bytes name 1.3.1 and the loader search path supplies 1.3.2 | 1.3.2 before trying the cache | — |

The named packet begins at file offset 198444, the nominal packet at 198548, and the loaded packet at 131072. The source SHA-256 is `9e0f74c96395f7eb3b708330124b3fd93b46b6db1f267bb5448797d260e4882a`. Changing only the pathname in the loaded packet gives `86173e280a30c50467e405aa0f4b71bd290d8b19bd4bac0a2c244b3959941492`. The 18 distinct AArch64 glibc loader binaries found through registered local Nix store paths also called 1.3.2 on that file. Each was invoked with its own glibc library directory. [Three source positions](shared-package.py) · [Test cases](loader-resolution.py)

The patched loader scans PT_NOTE entries in program-header order. A PT_LOAD must cover the note's virtual memory interval. The loader reads from the mapped virtual address, uses **p_memsz** for the scan bound and derives record alignment from **p_align**. The patch stops at the first recognized owner and type. It returns that descriptor if its length and final two NUL bytes pass validation. A failed check ends the scan with the absence sentinel, even if a later record would pass. Its resolver can try an exact provider after ordinary environment search and before walking a stable store RUNPATH. Thus even a correct prediction of the mapped descriptor leaves provider availability and the process search environment as inputs to a prediction of the call. [Note scan](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch#L32-L142) · [RUNPATH eligibility](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch#L185-L225) · [Provider search](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch#L238-L321)

## Can the declared and mapped note preserve different byte counts?

Yes, for the tested file inspector and patched loader. On the source, the first PT_NOTE's **declared file payload** is 124 bytes ending in `PKG\0keen`. Its **mapped memory payload** contains a 104-byte cache pointing at zlib 1.3.1 followed by a 20-byte foreign record ending in `PKG\0keep`. The two byte sequences have independent file origins. The emitted file removes the named cache and keeps both declared PT_NOTE payloads byte for byte. It advances the first note's virtual address from `0x30000` to `0x30068` and changes only its memory length from 124 to 20 among the two length fields. The mapped reader sees the foreign record by itself. [Whole-file construction](independent-extents.py)

The real patched loader switches from the cached **1.3.1** to the RUNPATH's **1.3.2**. The stock interpreter calls **1.3.2** on both files. An independent memory observer that reads `p_memsz` bytes starting at the note's virtual address sees 124 then 20 bytes, and the GNU build ID in the second carrier remains intact. The two file SHA-256 values are `b7724cc4cb7e8decfcbb42aa9bfd607d5c9c4acb678d7e637e27b6ec67b9e5a4` and `6997dde7a346206e5e898584f7bf7150cdf94c464272b699c12b03347e68ab88`. A premise requiring one common width excludes this observable result. A subscriber to the old virtual address or the original memory length can impose additional constraints. [Runtime replay](loader-resolution.py) · [Reader that uses the declared file length](../compact-editor/resolution-note/section-owners/observe.c)

The research Lean reader recovers the original byte slice on every successful, equal-width contiguous mapping (`inherited`). Its list law (`first_at`) selects the first recognized descriptor after a prefix of misses and uses its validity result. On these files the executable Lean reader returns the exact source descriptor and then no elected descriptor on each of its five page sizes, 4 through 64 KiB. The original named section reads the same descriptor and the final section is absent. The native calls exercised the host page size. The two laws cover the stated reader equations; equivalence to glibc on all ELF files remains open. [Semantics and laws](IndependentNote.lean) · [Whole-file checks](IndependentNoteCheck.lean)

## Reproduce the native consumer

The test build uses the PR's glibc 2.42 release tarball, its stable-branch patch and its loader patch. It uses the host compiler and a matching libc built in the same directory. This measures the PR's reader on AArch64 Ubuntu. The build below ran with GCC 13.3.0. The observed loader and libc SHA-256 values were `78099b6dd1d12ce8616f5efe121f7f2ee54df9bb73487ef4d4276c342722e2ca` and `2356e254c0aa9ff0e5aee588e375c344036ee190f9e9fdbdc95652a07495effa`; debug information includes the build path. [Pinned source selection](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/common.nix#L53-L108) · [Upstream glibc releases](https://ftp.gnu.org/gnu/glibc/)

Every successful virtual reading has the program header’s memory width, including a read across a zero-filled tail. The constructor chooses the new file width to be the length of the requested nominal payload. On the original file a read can end at EOF before the declared file extent. On this package, the nominal reader keeps 124 bytes while each virtual reader keeps a 20-byte foreign suffix. The original records propose file offset 198548 and virtual addresses 196712 and 196608. The file constructor checks each proposal against the surviving readers and original byte permissions. It selects 196712 and reproduces all 198,672 bytes of the separately constructed file on which the patched loader changed provider. The SHA-256 of that output is `6997dde7a346206e5e898584f7bf7150cdf94c464272b699c12b03347e68ab88`. The Lean test compares all bytes, the named answer, and loader readings for five modeled page sizes. [Widths](IndependentWidth.lean) · [Origin relation and header inverse](IndependentRow.lean) · [File constructor and theorem](IndependentFile.lean) · [Native provider control](independent-extents.py) · [Exact output check](IndependentNoteCheck.lean)

Three controls change only the original declared file extent to 104, 120 and 123 bytes while keeping the original memory extent at 124. The patched loader chooses the cached 1.3.1 on each original. Starting from those bytes, Lean produces the entire independent expected file with extents 104/20, 120/20 and 123/20, respectively. The 104-byte file reading ends at the first complete foreign record. The other two clip the last foreign frame in the nominal reading. All three published files select 1.3.2 through RUNPATH. This tests admission of an already unequal source, alongside the 124/124 original that produces an unequal result. [Source construction](independent-extents.py) · [Four native and Lean comparisons](loader-resolution.py)

At revision `847409f1a`, the independent row construction loaded 1,815 project-local lines across 13 modules. At that revision, the complete file constructor and its proofs loaded 5,707 lines across 49 modules. Adding the unequal-extent package checker brings that to 5,724 lines. The union of the file constructor and selected maintained editor was 8,324 lines in 69 modules. The file constructor currently requires contiguous file-backed readings at the enrolled virtual roots. Its current placement policy also derives aligned interior starts from the enrolled physical windows. [Linked interior placements and current measurement](dedicated-package.md) The checked header inverse also accepts other representable origins. [Source domain](IndependentAcquisition.lean) · [Placement counterexample](CarrierPlacementCheck.lean) · [Compiler import measurement](measure-construction.py)

### When may directory and payload assignments share bytes?

For in-bounds writes and retained ranges, there is a same-size file supplying every requested interval exactly when the write strings agree on each intersection and agree with retained original bytes. The witness is the existing left-to-right interval writer. The proof reuses Lean's byte-slice and list laws and the existing preserved-range theorem. It adds 111 lines. Its standalone closure contains 576 local lines across three modules. Adding it to the 5,707-line independent eraser at `306ebfc03` costs 111 further lines and retires zero. This result takes the chosen intervals as inputs. [Feasibility and constructive witness](IntervalAssignments.lean) · [Existing interval writer](../../editor/Editor/Header.lean)

On the 198,672-byte zlib library, place the detached named packet immediately before the section table. The earlier ordinary eraser accepts. Advance that packet by four bytes. Its retirement and the section-table assignment both require zeros in the first four bytes of section header zero. The eraser's disjointness check now refuses. The interval condition admits the same ordinary writes, which produce the entire independently prepared output. Changing one padding byte from zero to one keeps the original loader election but makes the two prescribed ranges incompatible. The loader still calls 1.3.1 on each original and 1.3.2 on the independently prepared output. The section directory assignment requires preserving a byte the running call never reads. The checker also enumerates all 59,488 combinations of a three-byte binary file, two in-bounds writes and zero or one retained interval. [Fixture and bytes](independent-extents.py) · [Original-source selections and finite enumeration](IntervalAssignmentsCheck.lean) · [Patched-loader comparison](loader-resolution.py)

From the repository root, set `PATCHELF_CPP` to the absolute path of a C++ binary built at `2b4b49d36b62690860414dd127f567be4f1f3208`. With the pinned Lean toolchain and proof dependencies available, add `--lean` to run the five-page and shared-interval checks. The replay defaults to the two Nix zlib paths in the fixture. Its `--other` option accepts an alternate installed zlib of a different version at an equal-width absolute path.

```sh
set -eu
test -x "$PATCHELF_CPP"
replay="$PWD/research/production-resolution-cache/loader-resolution.py"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
revision=77d4a63b9e7da072f348d1fdf10e76178f5e4317
base="https://raw.githubusercontent.com/NixOS/nixpkgs/$revision/pkgs/development/libraries/glibc"
curl -fLsS https://ftp.gnu.org/gnu/glibc/glibc-2.42.tar.xz -o glibc.tar.xz
curl -fLsS "$base/2.42-master.patch" -o base.patch
curl -fLsS "$base/ldcache.patch" -o loader.patch
sha256sum -c <<'SUMS'
d1775e32e4628e64ef930f435b67bb63af7599acb6be2b335b9f19f16509f17f  glibc.tar.xz
77a4be0285655055d66567e23fdbd56532e18ec3075323400804f4c2c051b6d7  base.patch
aebc556cef1c31dd65a7652cc6c69276de7c9df4e7cc8ddbb1a69b76100f7d26  loader.patch
SUMS
tar xf glibc.tar.xz
patch --batch --fuzz=0 -d glibc-2.42 -p1 < base.patch
patch --batch --fuzz=0 -d glibc-2.42 -p1 < loader.patch
mkdir build runtime
(cd build && ../glibc-2.42/configure --prefix=/usr --disable-werror --disable-profile && make -j8 lib)
ln -s ../build/libc.so runtime/libc.so.6
python3 -B "$replay" "$PATCHELF_CPP" "$work/build/elf/ld.so" "$work/runtime"
```

### Which resolution survives a path edit and its next use?

On the linked zlib originals described above, patched glibc 2.42 loads the cached zlib 1.3.1 before the edit. The stock loader follows RUNPATH to 1.3.2. With a requested path of `$ORIGIN/z`, the independent operation preserves each requested nominal width (124, 104, 120 or 123) and elects exactly 20 mapped bytes in every case. Those bytes contain the foreign PKG record ending in `keep`. The GNU build ID and the exported byte 42 survive. After moving the whole package to a different prefix, both loaders use its private zlib 1.3.2. Withdrawing that provider removes it from both resolutions. The earlier shared-width operation declined all four originals. [Edit](IndependentPath.lean) · [Original-only byte construction, live reads and relocation](independent-path-package.py)

The byte construction starts from the original cache packet, note directory and string table. It predicts the entire 198,672-byte file for each width and retirement choice. Enrolling the original file-width low byte and RUNPATH terminator together admits each predicted output. Enrolling the original memory-width low byte or the first path character individually excludes it. A second check computes the output using the Lean source theorem for each offered placement and compares those bytes with the executable. [Original source predictor](IndependentPathPrediction.lean) · [Whole result check](IndependentPathPackageCheck.lean)

| Original foreign descriptor sharing RUNPATH | Derived named-only result | Difference from earlier shared-width bytes |
| --- | --- | --- |
| Ends before the slash at index 68 | Advancing the note and fitting the original path both succeed | Only the original physical-address byte at file offset 480 differs. The independent encoding retains it. |
| Includes that slash at index 69 | Copying the surviving note back to its original start makes fitting possible | The entire 198,548-byte result agrees. |

The first of these files also permits all elected cache frames to be cleared. That policy excludes the second file at the offered placements. On a separate 124/20 control an isolated Nix store admits a marker in the two elected copies. Named-only retirement leaves a reference and clearing both removes it. Putting the same marker inside the retained foreign nominal bytes forces it to survive either policy. Withholding the marker from Nix admission suppresses the reference on the same output. These marker controls are separate from the live original cache pointing at the installed 1.3.1 provider. [Inputs and retained slash](path-choice.py) · [Registration replay](independent-path-package.py)

A relocated call alone cannot establish cache retirement. The glibc patch restricts cache use to stable store search paths, so it skips a surviving cache after SET to `$ORIGIN/z`. Pinned C++ removes the named cache on the width controls while leaving all 124 mapped bytes intact. Restore just the original RUNPATH spelling, or apply a second pinned SET back to the same stable store directory. On the C++ publication the patched loader resumes a cached call to **1.3.1**. On the independent publication, the same continuation resolves **1.3.2** with no cached-file trial. [Actual loader's stability condition](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch) · [One-field control and ordinary second command](independent-path-package.py)

The baseline selected executable (`3aff5d75`) declined bare SET on all six originals. Adding `--print-rpath` printed the old path before the same refusal. The final ordinary executable `e5270516` and the corrected preview `2ed7d1f3` both produced the same complete named-only bytes as the research entry for all six, with identical output files with and without the print flag. On the pinned upstream `build-resolution-cache-edits.sh`, C++ passes. The baseline Lean tool stops at the first cached SET. The revised native passes that step and stops at ADD-RPATH, so this is still a failing script. The intermediate native `0332d84f` reaches the same official step, but it still refuses the four independent-width examples because startup qualification requested the earlier cache reading. [Untouched official script](../../tests/build-resolution-cache-edits.sh) · [Both argv forms and official fixture build](independent-path-package.py)

To repeat, build the matched patched loader and libc as above. Run `python3 independent-path-package.py PINNED_CPP BASELINE_LEAN CANDIDATE_LEAN PATCHED_LD MATCHING_LIBC_DIRECTORY --official` from this directory. The runner builds the Lean prediction checker from source, registers the real bytes in a private Nix store, and builds the upstream test fixtures in a separate checkout.
