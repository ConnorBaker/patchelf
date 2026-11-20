# Dynamic-tag equality on Lean 4.29.1

Production change `b191031919204b916e6e5aa0c0a303f7cd8822c7` replaces the handwritten `DecidableEq DynTag` with `deriving Repr, DecidableEq`. The type has 17 named ELF tags and an unknown signed tag carrying a proof that its number differs from every named code. The old instance covered 324 ordered constructor pairs. The compiler handles all of them, ignores the proof field, and compares the signed payload for two raw tags. The public instance retains its name and type, and both implementations pass Lean’s axiom check with no axioms. Basic.lean goes from 1,029 to 945 physical lines. The production CLI filters and searches dynamic entries with this equality. [Original source](https://github.com/ConnorBaker/patchelf/blob/edf21a184ed8a642fd61429deb932266e04d1b83/lean/Patchelf/Elf/Basic.lean#L172) · [Changed declaration](https://github.com/ConnorBaker/patchelf/blob/b191031919204b916e6e5aa0c0a303f7cd8822c7/lean/Patchelf/Elf/Basic.lean#L172) · [CLI consumers](https://github.com/ConnorBaker/patchelf/blob/edf21a184ed8a642fd61429deb932266e04d1b83/lean/Patchelf/CLI.lean#L105) · [Audit output](controls.txt)

The semantic test is equality of wire codes. For every pair of valid tags, the existing left inverse that decodes an encoded tag proves that equality gives exactly the same Boolean as comparing their two signed codes. A separate implementation deciding equality *through* that left inverse gives the same mathematics but loses a judgemental computation. For arbitrary `t` with a proof of raw validity, `decide (.needed = .raw t h) = false` holds by `rfl` for the original and derived instances. The encoded comparison requires a proof. Both versions also pass a 22-tag executable matrix covering every named value, five raw values including both signed extremes, and CLI-style selection on each tag. [Proof, failing reflexivity probe and executable controls](Control.lean)

Lean 4.24 introduced a size-sensitive deriving implementation. On the production compiler its default threshold is ten constructors, so this 18-constructor type gets a constructor-index test before the comparison within the matching constructor. The deriving code explicitly detects proposition-valued fields. All measurements use the existing 4.29.1 SDK. Mathlib and a compiler upgrade are unnecessary for this change. [Implementation and default](https://github.com/leanprover/lean4/blob/v4.29.1/src/Lean/Elab/Deriving/DecEq.lean#L23) · [Proof-field detection](https://github.com/leanprover/lean4/blob/v4.29.1/src/Lean/Elab/Deriving/DecEq.lean#L142) · [Introducing commit](https://github.com/leanprover/lean4/commit/ccb8568756c19158356d744826ac5eba949cc849)

| Basic.lean measurement | Original | Derived |
| --- | ---: | ---: |
| Physical source lines | 1,029 | 945 |
| Median wall seconds across three leaf compiles | 2.211 | 2.016 |
| Median peak RSS, KiB | 467,452 | 447,312 |
| Public olean bytes | 1,035,904 | 809,104 |
| Generated C bytes | 391,362 | 398,253 |
| Median seconds for 8 million named-tag comparisons, full pair matrix | 0.0347 | 0.0424 |
| Median seconds for 8 million equal named-tag comparisons | 0.0361 | 0.1019 |

Leaf compiles share an established `Layout` import and separately freshly compile each committed `Basic` on AArch64 Linux. The recorded series binds each input to its Git revision and SHA-256. An earlier unpinned trial is excluded. The native microbenchmark directly invokes the compiled instance on immediate named constructors. Both implementations return exactly 470,588 matches for the mixed matrix and 8,000,000 for the all-equal matrix. The native control isolates the cost of the equality routine. These timings do not establish a whole CLI speed change. [Compiler samples](measured.json) · [Native samples](native-samples.txt) · [Native control](equality-loop.c)

A scoped `set_option deriving.decEq.linear_construction_threshold 19 in` before the inductive selects the other compiling implementation. In an isolated leaf it passes every proof and execution control, produces a 1,019,296-byte public olean and 392,079-byte C file, and takes 0.034 seconds on one all-equal run. That variant remains an alternative if profiling the production tool identifies tag equality as material. The selected change keeps the default and requires just the one deriving clause. Whole-suite acceptance belongs to the coordinated production build.

## Reproduction

Use a checkout containing both pinned production commits and a compiled `Patchelf.Elf.Layout` from the baseline. Supply the 4.29.1 Lean executable, the project’s `.lake/build/lib/lean` directory, and a new output directory. The replay extracts each source with Git and writes its fresh artifacts separately.

```sh
python3 replay.py --repo "$PATCHELF_REPO" --lean "$LEAN_SDK/bin/lean" \
  --imports "$BASELINE_BUILD/lib/lean" --output "$NEW_OUTPUT"
sh native.sh "$LEAN_SDK" "$NEW_OUTPUT"
```

## Actual command on Samba's net executable

The cache/NOTE-corrected original `b9cad279` and its derived-equality successor `74ceefd7` differ only in Basic.lean. I scanned installed AArch64 ELF executables in `/usr/bin` and chose the one with the most DT_NEEDED entries. Ubuntu’s `samba-common-bin` 2:4.19.5+dfsg-4ubuntu9.8 supplies `/usr/bin/net`, which has 62 DT_NEEDED entries among 88 live dynamic entries and occupies 1,137,616 bytes. Its source SHA-256 is `bb9810a5f8ac07411aea5da2a1418b9cd5ca7f6b3f20696fa2870df8ee363665`. [Exact production source diff](https://github.com/ConnorBaker/patchelf/compare/b9cad279e855ea25c78431b77dda203ff3090a35...74ceefd79c8c81e2f95967e37b4f64eca188db3d) · [Binary hashes, fixture and all samples](cli-samples.json)

Both CLIs printed the same 62 names in order. Both `--add-rpath '$ORIGIN'` commands emitted SHA-256 `f56424025dcefac3f8c50cff16f334aab93b283ce908ddb7d42259b936c9b347`. Each edited file reopened with the same NEEDED list and the new path `/usr/lib/aarch64-linux-gnu/samba:$ORIGIN`, and executed `--version` with the original answer. A preliminary scratch operation replacing the entire path with `$ORIGIN` lost Samba's private library directory and failed to load; appending keeps that dependency available. [Runnable commands and assertions](cli-benchmark.py)

The timed read command takes eight copies of the input path in one invocation, printing 496 names. The timed edit writes a fresh output and its hash is verified after every run. The two CLIs alternated first and second in 24 pairs per operation on logical CPU 16. Each variant received a warm-up. The table uses per-pair ratios and an illustrative 95% paired bootstrap interval. A second series repeats the same workload on the original binary under both labels. [Matched runs](cli-samples.json) · [Identical-binary control](cli-sham.json)

| Operation | Derived/original median paired wall ratio | Paired interval | Derived/original child CPU ratio | Same-binary wall ratio (interval) |
| --- | ---: | ---: | ---: | --- |
| Read eight files | 1.013 | 0.902–1.033 | 1.021 | 1.007 (0.840–1.195) |
| Append one path | 0.974 | 0.946–1.003 | 0.976 | 0.985 (0.735–1.168) |

These measurements establish identical results on a heavily linked real file. They leave the cause of the small timing differences unresolved. The same-binary control ran later under different host contention and itself showed a 1.022 child CPU ratio on the read. Startup, parsing, per-process allocations and file I/O all contribute, and the paired bootstrap does not remove changes in host load. There is insufficient evidence to replace the default with threshold 19 on whole-command performance grounds. Threshold 19 remains a leaf comparison; no third native product was built.

```sh
python3 cli-benchmark.py --cpu "$CPU" --original "$B9CAD_BIN" --derived "$JOINED_BIN" \
  --fixture /usr/bin/net --json joined.json
python3 cli-benchmark.py --sham --cpu "$CPU" --original "$B9CAD_BIN" --derived "$JOINED_BIN" \
  --fixture /usr/bin/net --json identical-binary.json
```
