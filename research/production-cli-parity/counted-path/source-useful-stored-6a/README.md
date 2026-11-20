# Changed counted path from an original loaded ELF

On donor `6a7387dfb0f195837b8b9a9e20da905420fff0a4`, the Lean theorem `CountedStored.selected` says that if the original resource computation succeeds, the production `chooseRawSet` succeeds for **every** ordinary candidate, changes the file, and reacquires its complete registered path/name meaning. Each linked path index must designate the complete counted operand plus final NUL. Each registered mapped path must interpret the prefix through the first NUL. All other ordered registered path/string observations, registered symbol names and numeric policies are retained. The candidate proved to exist also preserves the registered runtime relocation observation. The public theorem quantifies over the result selected by the chooser. [Theorem](source/Public.lean) · [Source qualifier and effect equations](source/Realize.lean)

The source witness is a 73,728-byte, glibc-loadable AArch64 shared object. Its named DYNAMIC contains a RUNPATH at pool index 38. One independently backed runtime DYNAMIC has no such entry. The 81-byte shared pool already contains the counted operand `stub\0libactual-observed-version.so.1` at index 1. For RUNPATH, the chosen output changes exactly three bytes at file offsets 65320, 73584 and 73592. The actual fresh reader observes one linked role and two program-header origins in each of its 4 KiB and 8 KiB worlds. glibc opens the original and each of the six alternative outputs and resolves `stub`. A forced RPATH additionally changes the linked tag. [Exact digests, byte differences and native probes](results.json)

The source constraints are a bounded existing counted spelling in every acquired pool, compatible scalar index choices, source-backed independent header/table/relocation/hash/symbol and string reads, a nonempty visible prefix, an unmet source meaning, and an extent sufficient for the proposed common active row count. The active count comes from realization policy. Six and eight fail the source admission for different original-byte reasons. Seven admits both path modes. The source classifier computes each role's scalar values and strings on original cells plus the proposed assignments. Its decisions inspect no candidate file. In the first source spelling pass, multiple overlapping claims agree with original bytes, which makes that entire write exactly the original file. This removes an intermediate readback obligation. [Byte identity](source/Frame.lean) · [Source assignment](source/Use.lean) · [Linked provenance from the actual reader](source/Linked.lean)

The alternative candidate comparison holds source, operand and path mode fixed. An ordinary error or a rejected identity selects the three-byte RUNPATH edit. Supplying the valid moved-pool candidate as the ordinary result selects a 127-byte RUNPATH diff with identical registered effects. The proof uses the actual preference ordering and does not prescribe either layout. [Replay program](source/Alternatives.lean) · [Measurements](results.json)

## Source and proof cost

A fresh empty object directory rebuilt all 56 non-SDK modules. The endpoint imports 7,609 physical lines, comprising 4,922 in 20 production modules and 2,687 in 36 research modules. Of the latter, 2,242 lines in 29 modules are the existing source-qualified application observation, 96 are the existing choice law, and 349 are the new proof. The pinned SDK contributes another 814 modules and 329,954 physical lines. The earlier present-runtime stored producer had 928 research lines and 4,500 production lines but stopped before fresh role success. The earlier section-only chooser carried 2,790 research lines, 32,519 production lines and 1,778 Cli lines through its public flag writer. These endpoints have different scopes. [Dependency manifest and source hashes](manifest.json) · [SDK and non-SDK measurements](cost.json)

The complete theorem here is bound to the production donor's pure chooser. The normal file command and a subsequently strengthened writer's nominal and mapped object observations require their respective additional arguments. The integrated successor adds an existing-scalar candidate before the raw-spelling pass, which can simplify the source qualifier. See the tracked plan for the selected revision.

The integrating reviewer replayed the proof in an empty build directory from freshly extracted sources. The complete 56-module manifest, including every recorded artifact digest, matched. The two accepted result hashes also matched the normal c49d2ae8 native CLI on the same original operand. Opening those two normal outputs with glibc returned paths `29 stub` and `15 stub` and resolved the symbol `stub`. This establishes actual output agreement on this source. The universal theorem is still about the donor chooser. [Compiled scope and source-level contracts](source/Public.lean) · [Source and output digests](results.json).

## Reproduce

Use Lean 4.29.1 on AArch64 Linux, a clean donor checkout at the SHA above, Python 3 and a fresh output directory. The archive contains the imported pre-existing research modules. The script compiles every imported production and research source using the SDK, checks compiler-reported dependencies, rejects warnings and runs the original qualification and emitted-byte readback.

```sh
mkdir -p "$work/reused"
tar -xzf research-sources.tar.gz -C "$work/reused"
xz -dc p1m0.so.xz > "$work/p1m0.so"
python3 replay.py --sdk "$sdk" --production "$donor/lean" --research "$work/reused" \
  --new "$PWD/source" --out "$work/objects-and-results" --source "$work/p1m0.so" --operand "$PWD/operand.bin"
```
