# Reusing the elected output in the actual path checker

This is one isolated performance candidate on production
`d18b3f3f00c960ecee78f79ac7eb52c58e5f1681`. Its product change is
`aafbeef41c063c8afc9d586f4a090c11794a82fc`. It is **not selected production**
and is **not a concision result**. No native editor was linked or rebuilt.

The actual normal path passes through `MappedPathSet.check` or
`PathOccurrences.check`. Both already elect the output's `PathNameSource`, but
`retainChanged` called `initialObjects out`, which elected it again. Counted
`checkRaw` elected it once more after the checked result. The candidate reuses
the actual output reading in these continuations. It retains the old independent
source read and leaves the final `Flags.publishFlagFile` check in place; that
check already uses its actual source and emitted readings directly.

The runtime factors are `retainChangedUsing`, `checkElectedUsing`, and the
internal `checkRead` continuation. Lazy callbacks retain the original byte
identity shortcut and the position of relocation/object errors. The existing
`checkElected` interface keeps its original behavior even for arbitrary supplied
source/target values. Internal callers use `checkRead` only after acquiring the
actual output roles. No extra applicability predicate or target check is added.

## Exact laws and discriminator

Two strict, warning-free Lean comparison modules prove:

- `check_eq`: every input/result/error of actual `MappedPathSet.check` agrees.
- `raw_eq`: every counted operand, arbitrary source role argument and result
  agrees with the original actual `checkRaw` body.
- `occurrences_eq`: every input/result/error of actual `PathOccurrences.check`
  agrees, including the multiple-occurrence branch.
- `checkElected` remains definitionally equal to its original body.

The conditional bridge `read_eq` uses the equation from the actual output
reader. It does not presume that arbitrary supplied roles came from the bytes.
A real file with a sized object demonstrates why this matters: append one inert
zero byte, and supply fabricated empty role metadata. Original `checkElected`
succeeds, while naively substituting that metadata for the actual output object
reading wrongly refuses with `initial object data changed`. The retained wrapper
preserves the original success.

All public comparison laws use only the standard three axioms (some use two).
The 72 paired fixture inputs compare both raw and occurrence checkers, including
24 raw successes, exact refusal messages, identity candidates, empty output,
three counted byte operands, four independent linked/mapped path patterns and
both modes. They are finite regression evidence in addition to the all-input
laws. The portable fixture archive contains only the explicitly hashed ELF files
and operands used by these controls.

A prior `checkRaw` one-election experiment already existed at
`/tmp/patchelf-2cc-read-once-sXrGxdR9`, receipt
`e863e895b6d1d2edae5037d45bdbd02479a385f0b6f437b82fcbbf54ea6a7619`.
It had 45 comparison lines and a one-line production increase. Its approach was
reused here; this packet does not claim that idea as a new retirement.

## Cost and actual normal operation

The compiler-selected `Main` source closure includes meta imports. Membership is
unchanged at 105 project modules. It grows from 29,287 to 29,302 physical lines
and from 26,253 to 26,265 nonblank lines. The two comparison modules add another
143 physical lines outside shipping production; embedded original definitions
are included in that count. Controls and replay machinery are separate. Nothing
is retired. Source-reverse compilation through `Main:olean` succeeded, without
building a native executable or duplicating a suite.

The **actual** public `CLI.runFlags` normal SET operation ran on the installed
8,288,104-byte Nix CLI source. Each run wrote a physically distinct destination.
All four outputs have SHA256
`095569833aedc36ec7618f3d009738fecb8468355f41574f65086b219ab730a4`,
and the source hash remained
`099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d`.
The exact ordinary UTF8 request was passed inline. `Normal.lean` invokes the
existing public function; it does not implement an editor.

| Interpreted run order | Wall seconds | User seconds | System seconds | Peak RSS KiB |
| --- | ---: | ---: | ---: | ---: |
| Original 1 | 88.77 | 44.53 | 1.16 | 1,673,004 |
| Candidate 1 | 70.80 | 41.73 | 0.63 | 1,740,076 |
| Candidate 2 | 49.83 | 41.38 | 0.40 | 1,752,832 |
| Original 2 | 100.61 | 43.00 | 0.55 | 1,772,640 |

Mean user time fell about 5% in these two repeats. Wall time was heavily noisy
on the shared machine; there is no claimed wall-time speedup, memory win,
statistical benchmark, native timing, or benefit for every input. This modest
interpreter result does not establish an architectural concision win. A native
performance decision would need a later coordinated build.

An initial interpreted `@file` run could not resolve the existing
`readArgumentFile` external implementation. It is recorded as a harness limit,
not a product refusal. The exact inline request then exercised normal public
parsing, computation, publication and file writing successfully. Earlier
comparison/elaboration and indentation failures are preserved in the receipt's
incident list; only the final source/reverse/proof passes are claimed.

## Replay

Supply a coherent compiled candidate source tree at `aafbeef4` and Lean 4.29.1:

```sh
python3 replay.py --lean /path/to/lean-4.29.1/bin/lean \
  --candidate /path/to/candidate/lean --output /new/replay-directory
```

The replayer checks all selected project source hashes, freshly compiles both
comparison modules with warnings as errors, and executes the archived paired
controls and arbitrary-role counter. It does not certify historical compilation
ancestry or compile production. `inventory.json.gz` records actual compiler
imports and current facet hashes; `final-reverse.log` and `timing.json` retain
the source-bound outcomes. Installed timing can be repeated with
`lean --run Normal.lean --set-rpath '<exact request>' --output <new-file> <source>`
and the corresponding original/candidate coherent import roots. No build or
performance claim transfers to a later production source automatically.
