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
