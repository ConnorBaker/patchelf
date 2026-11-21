# Corrective normal native: split zero-fill object payload

**Candidate 86f63c64f**, parent selected **b1fdcd302** (same executable source as f2c1d1e99), retains the selected staged path mover. Only `ClassObjects.lean` changes, **+9 physical lines /103→112**. The exact `zero-fill.patch` SHA256 is `69d394ed812f77011a80dac6ef61018ea918341381396f08f7b84c285415ee66`; original source SHA `51fe13c9198ef682401fa2c8a3c3be1ad3171c963e3235444d8917373dcff49c`, candidate `979d478c597327c677cab8ed61c820e13737452cafa7b50477ece7cb67a4c875`. Source is permanently pinned at `refs/archive/patchelf/20261121/split-zero-native-86f63c64f`. This receipt does not promote the candidate.

## Actual gained ordinary operation

`public.json` records 24 actual normal commands: four GNU-linked AArch64 DSO forms × fresh/sentinel destination × selected/corrected/upstream. The shared command is `--force-rpath --set-rpath '$ORIGIN/lib' --output DEST SOURCE`, replacing original RUNPATH `$ORIGIN/initial-private-lib`. Every original hash is checked unchanged. Fresh failure creates no destination; failed sentinel writes preserve its bytes and mode 0640.

The baseline linked and spare-PHDR forms still succeed with byte-identical selected/upstream outputs. The split form has a genuine exported 2 MiB BSS array, whose initial image spans adjacent selected zero-fill regions. Selected f2c refuses `unsupported i386 runtime extent`. Corrected native succeeds with output SHA `72a9560488dc…`, **exactly matching upstream bytes**. Both fresh and preexisting destinations work. Default validation, independently read RPATH, actual `dlopen`, full 2,097,152-byte array SHA and four exported getter samples all pass; the entire array remains zero. `public.log` records native CLI time approximately 34 ms fresh /45 ms sentinel for this gained success, with loading/hash checks outside that timing.

The `file-prefix` variant is an independently executed **nonzero negative/profile boundary**: a selected mapping contributes ELF magic at the array midpoint; whole-array hash and getters `[0,0,127,0]` witness that actual difference. Corrected native keeps the old refusal and destination behavior, while upstream succeeds and preserves the nonzero image. This valid mixed payload remains an explicit parity gap; it is not called unsafe or invalid merely because the current observer refuses it. No new unreadable native customer was invented: unreadable/interior/unmapped classification controls belong to the accompanying core proof. Their status is distinct from this real loaded nonzero control.

All four input variants and their GNU C/linker provenance have a **single** byte source at `../../native-split-zero/fixture-inputs.tar.gz`, from receipt **cfe801a94f58e166a943eb174b56aa452ee5a4c4**. The same existing `replay.py --guest` observes arrays/getters. The direct actual candidate reader replay (`ProductProbe.lean`, `product-readers.json` there) additionally verifies 40/40 original role readings plus full `initialObjects`: linked/spare/split produce symbolic `(2097152,none)`, while file-prefix remains nonuniform/refused. The fixture archive is referenced, not duplicated here.

## Semantic connection and bounded cost

The actual `objectPayload` retains its existing single-cover fast path. Only when the extent exceeds physical source size and its exclusive end fits the format address space does the new interval decision admit a symbolic zero result. It checks the source start and each LOAD file/zero start and exclusive end through the **same ordered `initialByte` classifier**; it does not materialize 2 MiB of bytes or infer zero from a section label.

The sibling actual-patch proof `../ZeroCells.lean` SHA `32f13431b90aaa87ae05ae200ed719cb7b9fc35c52acedce2d9c808f8f074fa3` proves `uniform_iff` (the finite decision iff every in-span selected byte classifies `.zero`), extensionality, `offsetZero`, exact `changedOnly`, and **`keepsSuccess` for every prior successful objectPayload result**. The exact legacy body is recovered from selected Git source. `../verified.json` SHA `eb3c3faec6700fc11a585d4eb5470387f0941aafac979fac9f43b0a14759ba7b` records strict kernel/std3 checks. This core preservation theorem is stronger than these finite examples; it is not an all-input ordinary CLI success theorem.

There are 1+4L candidate boundaries and each uses the existing ordered layer classifier: source-level work is O(L²), independent of byte extent (ordinary Nat arithmetic costs remain). The original fast path remains before that work. Core **interpreter**, not native, medians reported in the proof packet: one-cover baseline/endpoint-only/patch 2.95/1681.88/1.65µs; 32-way split 13.72µs(old refusal)/1881.10/1518.49µs(new success); bounded mixed 7.35/13.54/7.47µs. Refusal time is not presented as equivalent useful-work performance. The native command timings above measure the actual normal operation separately.

## Build, bindings and broader controls

One clean normal Lake/native build passed both defaults,312 jobs, using pinned Lean4.29.1 and Cli7802da01beb530bf051ab657443f9cd9bc3e1a29. No duplicate native build or one-write mover change was made. Native SHA256 **`9e367fdcdb5183cdd289ae573e88d40444229c2ddd25ae2ae48602869d3f58ab`** has a permanent verified compressed archive at `~/.cache/patchelf-research/verified-native/<SHA>/patchelf.zst`.

`main.json.gz` SHA `7e393b7de39734d8e8975a118d2191346b7979db91488462bf762c6ad3d0d4f8` binds the actual 146-module Main graph: **34256 physical /30697 nonblank,343 direct imports,2834 compiler module bindings,148 AOT objects/libraries**, all source Git bytes, four interface facets, actual compiler setup/imports and native material. Baseline and delta are derived from Git, not reused summary constants: selected Main 34247 physical /30689 nonblank; candidate +9/+8, no new product module or import.

The same built binary was used by the sole suite owner, receipt **9d1c27d14acf6c76fe9861e9bb0023071c2f3b58**, sibling `product-suite/zero-extent-86f63c64`: all 160 named and 42 installed outcomes, historical eight literal/counted object/shadow controls and four cache controls match f2c exactly. The gained split-zero success and open mixed-payload gap are the separately recorded central matrix, not hidden in the installed cohort. The existing ordinary source-family theorem and actual Bash command were rebound on this same tier: complete260-kernel replay passed; original Bash SHA7645d8… still has its source certificate and identical dca3b4… output (1178480 bytes). See `../../native-split-zero/public-fit`. The historical certifier declines all four GNU DSO controls: linked/spare/split miss its DT_VERNEED source-profile requirement, and the mixed case encounters the old extent limitation earlier. **There is no new split-BSS whole-public source-usefulness witness at this baseline.** The proved core zero interpretation, finite gained native operation, preserved Bash source theorem and still-open new whole-public implication are distinct evidence.

## Portable no-build replay

From this directory, using physically separate decompressions of the verified selected f2c (`e723ae6f…`), corrected (`9e367fdc…`) and upstream (`48efde6a…`) archives:

```sh
python3 replay.py SELECTED_F2C CORRECTED UPSTREAM
```

The self-removing runner checks all exact executable hashes, extracts the existing four by-value fixtures, runs 24 ordinary commands, validates every successful output and independently loads/hash-checks full arrays and getters. Its frozen comparison excludes measured timing only. It passed on the actual native. No compiler, qemu or fixture rebuilding is used. `--record FILE` saves a fresh result.

## Cleanup

Suite, package-reader, mixed-study copy and fitting source-family proof loans have all explicitly released. The latter preserved its necessary exact inputs by value. Final bounded incoming-link/process/open-file checks, reclaimed allocation and stage disposition are recorded in `cleanup.json`. The isolated stage/worktree is now absent, with zero incoming references on the immediate repeated scan. **415,301,632 last-link allocated bytes were reclaimed**;142,528,512 bytes of shared inode allocation remain in independently owned by-value consumer copies (not counted as reclaimed). SDK, private/user source repositories and permanent evidence are not retired.

## Later source-usefulness addendum (2026-11-21)

The earlier transport result above accurately recorded the historical qualifier declines at that time. A later separately sealed proof, `2fef557235ee18826a3101679352345d39672ed3` at `native-split-zero/public-fit/supported`, establishes complete original-source→ordinary `flagFile` usefulness for the genuine linked, spare and split DSOs and original Bash, retaining the mixed/file-prefix refusal on this86 baseline. The earlier receipt and immutable comparison scope are preserved; this addendum supplies the subsequently proved whole-command witness.
