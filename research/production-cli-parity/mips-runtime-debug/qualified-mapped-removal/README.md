# Source-qualified MIPS dependency removal through the production command

Production `68a28ee6` can remove `libfoo.so` when the name exists only in the runtime DYNAMIC table. The source conditions in `Available` imply success of its actual mapped writer, rereading both linked and mapped observations from its emitted bytes, and the behavior of its normal process entry for the literal request below. The qualifier supplies its evidence from the input and the requested row assignments. [Public and emitted-byte theorems](sources/Join.lean) · [Executable qualifier and certified bytes](sources/Certify.lean)

```sh
patchelf --remove-needed libfoo.so --output OUT INPUT
```

| Elected observation | Original redundant-provider fixture | Certified output |
|---|---|---|
| Ordered linked NEEDED names | foo.so, libc.so.6 | foo.so, libc.so.6 |
| Ordered mapped NEEDED names | libfoo.so, libc.so.6, foo.so | libc.so.6, foo.so |
| Active relative debugger row ordinal | 14 | 13 |
| Mapped debugger address | 0x420010 | 0x420010 |
| Natural guest exit | 46 | 46 |

Deleting the sole provider name on the second fixture also meets the ELF operation contract. That guest subsequently reports an undefined symbol and exits 127. A preload diagnostic permits independent debugger inspection in that case. The source certifier and the normal production command emitted identical whole files on both originals. The extra valid name, provider symlink, live GDB readings, and the role of the unused NULL operand are documented in the [native production controls](../referent-selection/normal-68a28.json). [Fixture and expected-output hashes](manifest.json)

## What supplies the proof

* The source's physical and nominal-runtime readers agree. Each original physical NEEDED reference resolves to bytes different from the requested name. Induction on the existing writer's own row loop yields its byte-identical first candidate. At least one independently mapped role must lose an occurrence, so that candidate fails the requested action. [Original writer identity](../source-compaction-rows/PrimaryIdentity.lean)
* `prepare` uses the same role election, pools, stable row compaction and byte equations as the existing program. The all-input theorem `same` factors the actual `removeMappedMips` computation through this source plan, including its failures. Its finite licence requires agreement at shared output bytes and protects the elected original reads. Each reached row and its first NULL must be justified by a proposed source assignment. Moving a slot-relative debugger row changes its displacement by the old-to-new slot difference. [Source-only plan and all-input equation](sources/Plan.lean) · [Whole-row theorem](../source-compaction-rows/MipsRowPrefix.lean)
* The actual output re-elects the ELF view, LOAD worlds, program-table origins, DYNAMIC extents, pool bytes and debugger permissions. The compressed rows yield the source's ordered role-specific filter, including all duplicates and retained interleaving. The comparison includes both main-executable and DSO roles at all five eligible page sizes on each admitted fixture. Numeric origin, intact nominal DYNAMIC and pool, contiguity, source first-NULL fit, membership of assigned words and finite read permissions are resources for this realization. [Actual role reader](sources/Role.lean) · [Program selection](sources/MipsPrelude.lean) · [World-wise readback](sources/MipsRoleAction.lean)
* The original no-cache query reports its actual read spans. The source qualification checks those spans against all proposed assignments. Replaying the nominal relocation sample under its own protected ranges derives the mandatory fallback relocation check. The compiler erases the resulting proof terms. The source certifier does not execute any target readers to decide these conditions. [Original gates](sources/MipsGates.lean) · [Relocation replay](sources/MipsNominal.lean)
* The process theorem reaches the existing argument parser, debug setup, file read, output write and conditional chmod. Its environment condition identifies the initial bytes only at the actual reached read. Equality to the reference IO action preserves read, write and chmod failures through the production error handler. Success of unrestricted external IO, provider resolution on arbitrary hosts and all MIPS ABI state remain outside the theorem. [Public IO](sources/MipsPublication.lean) · [Literal process entry](sources/MipsNormal.lean)

The source profile targets nominally absent, genuinely mapped occurrences of this fixed command on Linux ELF32 MIPS. Common-table, already-absent and other CLI requests have separate execution or proof evidence. Within the footprint the same byte may have several owners if their requirements coincide. A runnable shared-table control requires both index 152 and index 162 at physical word 0x20004 when removing a role-specific name. Production refuses before publication. On that same file, removing a name selected by both roles succeeds, and the guest returns 46. This distinguishes a specific in-place conflict from the feasibility of other placements. [Conflicting and compatible shared-word controls](../shared-table-pools/README.md) The public ELF projection concerns the registered tag/text rows, debugger destination, and actual publication checks. Applications can also read their own headers or arbitrary mapped bytes. No general application equivalence follows.

## Cost and replay

The matched production main source closure stays at 90 modules and 26,307 physical lines. The additional research proof-and-certificate closure imports 19 project modules totaling 1,428 physical and 1,330 nonblank lines, bringing the combined closure to 109 modules and 27,735 physical lines. This is proof coverage for a concrete public operation. It retires zero production lines. Five modules totaling 457 physical lines reuse the prior row and relocation proof sources unchanged. A 186-line metadata proof adapts the earlier view interpretation to the current header guards. The remaining 785 lines include proof-local normalization of the original row-plan producer. Exposing that plan from production could eliminate its duplicated source prefix; this cut retains the original executable and proves the complete factorization. The counts exclude the external dependency, SDK and the separate replay harness. [Module inventory](manifest.json)

Use a clean worktree at `68a28ee6f0fd1fa11849bffc40ea71d4e410418c` and its pinned Lean 4.29.1. Build its CLI with its normal Lake project, then compile all research modules into a fresh output directory and replay the two compressed inputs. The invocation records the writer digest as provenance, checks each original and output digest, compares the entire independently generated files, and audits the public theorem dependencies. `$proof` points to this document's directory in the research checkout.

```sh
git worktree add --detach "$build" 68a28ee6f0fd1fa11849bffc40ea71d4e410418c
(cd "$build/lean" && PATH="$sdk:$PATH" "$sdk/lake" build patchelf)
python3 "$proof/replay.py" --sdk "$sdk" --product "$build/lean" \
  --writer "$build/lean/.lake/build/bin/patchelf" --out "$fresh"
```

The strict build uses one worker, 200,000 heartbeats and warnings as errors per module. Its selected source hashes are explicit. In particular, the compiled primary-identity lemma comes from the independently frozen sibling package. A same-name failed draft from an intermediate scratch directory is excluded. The first package replay selected a historical 187-line metadata proof by its filename and failed compilation. Its replacement is the exact 186-line source revision used by the integrated proof; the two source hashes differ. [Replay implementation](replay.py)

The published replay rebuilt all 19 selected sources in a fresh directory and obtained the two exact public output digests beginning `fa6cb4d2` and `d7aa0f0d`. The first draft of the replay harness needed an explicit `IO Unit` type for its fixture reader. A separate reviewer reran the kernel checker for the final theorem and certifier, audited 776 owned declarations, and exercised seven command cases including repeated removal and destination failure. [Fresh published replay](verified.json) and [independent review](../source-compaction-review/README.md)
