# Independent review of the AArch64 relocation-name policy

Frozen RelocationPublic 241d2672 proves that a source `Ready` implies actual RUNPATH setter success, the existing requested string/declared-symbol effect, and readback of the same ordered relocation-name observations in the emitted file. RelocationChoiceMain acfa559c elects the AArch64 value-equation policy. `readDemands` first requires each row in that role to have a supported type, filters by the elected query predicate, and reads a mapped symbol cell and terminated name for the remaining rows. MAIN and PLT remain ordered separately, including duplicates. A second policy retains all encoded ordinals. The checked reduction of its shared reader step to a map over every row holds for arbitrary source, symbol coordinates, and rows. [Compiled all-encoded specialization](AllEncoded.lean) · [Exact source and compiler edges](compiler-dependencies.json.gz)

The selected AArch64 policy queries ABS64, GLOB_DAT and JUMP_SLOT; it omits both ABI NONE spellings and RELATIVE. Other types decline. The existing strong reader still interprets the whole selected DYNSYM section and the DYNAMIC string references. Source `Ready` supplies readable source roles, retained cells, branch-specific writer resources and clearance, with stored preferred before fresh. The new extra guarantee is a name observation for these writer branches. Capturing full typed rows inside a reader and checking whole-range clearance do not independently put site, addend and type into this frozen public Effect. A stronger explicit role law needs its own source-based theorem. [Baseline semantic distinctions](../relocation-choice-independent/README.md) · [Both ABI NONE spellings](https://github.com/ARM-software/abi-aa/blob/2025Q1/aaelf64/aaelf64.rst#relocation-code-ranges)

The domains cross. On apt, all-encoded returned 33 MAIN and 25 PLT entries while the AArch64 policy returned 29 and 25. Putting a physically unmapped ordinal in an ignored RELATIVE or NONE let the new setter succeed where the old all-encoded setter declined. Changing only the type to IRELATIVE while retaining an ordinary ordinal gave the opposite result. An unmapped JUMP_SLOT still declined under both policies. Giving the first PLT symbol ordinal 3 and a nonzero empty name beyond a truncated DYNSYM count still declined the damaging fresh write and accepted a preserving stored write. All 20 real CLI runs preserved input bytes; the seven new successes were re-read from their own headers. Matched old/new acceptances on pristine apt, bluetooth-sendto and the shortened stored case emitted identical bytes. [Full output equality, refusals, source hashes and ordered names](replay.json.gz)

A symbol-name query is a different observation from a loader's version-table access or the ultimate bound address. glibc 2.39's AArch64 counted relative prefix skips the version-index lookup; moving the same RELATIVE outside that prefix can fault on an unbacked ordinal. Eager and lazy JUMP_SLOT also handle a nonzero addend differently in the native fixture. Both facts have distinct executable controls. [Source-rooted eager VERSYM projection and native controls](../eager-versym/README.md)

## Verification and cost

The independent build reused 398 verified strong-parent modules and four source- and artifact-identical codec modules previously compiled in the independent all-encoded build. It freshly compiled the other 17 frozen modules, including every source-reverse dependent of the changed policy. All 270 owned declarations in the fresh modules passed standard-axiom audits. Including the prior four gives 502 audited declarations, 8,568 available project bindings and 2,868 actual transitive bindings with zero mismatches; every measured fresh compiler run was warning-free at 200,000 heartbeats. [Audited module inventory](verification.json) · [Raw stage bindings](all-bindings.json.gz) · [Prior source authority](../relocation-choice-independent/README.md)

| Project-source closure | All-encoded | AArch64 policy | Difference |
|---|---:|---:|---:|
| Actual setter CLI | 19,479 | 19,515 | +36 |
| Public useful theorem | 20,187 | 20,273 | +86 |
| Theorem and actual setter CLI | 20,200 | 20,287 | +87 |

Counts are physical lines in each unique transitive project-source closure, including compiler-reported meta imports and excluding SDK/mathlib library sources. The joined closure is 187 modules, 18,400 nonblank lines. The two elected name meanings and admitted domains differ, so the differences measure the implementation cost of this choice, without implying an equal-contract saving, production retirement or performance result. [Compiler-derived roots and nonblank counts](cost.json) · [Measurement implementation](measure.py)

For replay use the recovered Lean 4.36.0-rc2 Lake, pinned mathlib, both assembled frozen source roots and their separately coherent imports. The runner creates a fresh working directory, uses real relative paths with spaces and checks each pre-existing destination sentinel on refusal.

```sh
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --new-imports "$NEW_IMPORTS" --old-imports "$OLD_IMPORTS" --new-source "$NEW_SOURCE" --old-source "$OLD_SOURCE" --out "$OUT"
```
