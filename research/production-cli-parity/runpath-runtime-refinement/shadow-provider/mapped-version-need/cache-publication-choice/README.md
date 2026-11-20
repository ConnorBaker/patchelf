# Publication choice and the Nix cache observation

Keep production `136f2c8e` and its original proof as the selected implementation. This experiment changes where the public command chooses output bytes. For two simultaneous foreign NEEDED substitutions, the complete experimental source theorem is 182 physical lines shorter. The experimental caller adds 16 production lines and can turn an old refusal into success. The native trials have yet to demonstrate a real source that benefits from that change. [Original public theorem](../original-occurrence-success-136/README.md) · [Experimental production diff](candidate.patch)

## What the command computes

The original publisher checks the input and chosen output for a Nix cache on a changed foreign file. The experiment retains that ordering. If the source query passes and the first output fails the cache query, the actual replacement-only branch can try the joint occurrence plan. It computes that alternative from the original bytes and original pairs. If either the alternative construction or its cache check fails, the caller returns the first cache diagnostic. The initial replacement and any print actions still precede publication. Other command branches supply an unavailable alternative. [Publisher and actual flag call site](candidate.patch)

A previously cache-approved first output retains its bytes for every alternative. An unavailable alternative gives the same successful value or error as the original two-query calculation. The source qualifier reads the original cache query once, retaining its actual read spans. It requires compatibility between those bytes and the joint occurrence assignments. It inspects no source-specific range for an earlier writer. Either the first plan both realizes the request and passes publication, or a source-authorized joint plan does. [Cache equations](source/PublicationChoice.lean) · [Source resources](source/SourceChoice.lean)

For the concrete two-option cyclic swap, the public theorem proves all of the following from original-file admission. The actual replacement computes an initial output, the actual publisher chooses the final bytes, the final file re-elects the required linked and mapped dependency and version meanings, the foreign operand check succeeds, and the final cache query succeeds. The literal command reaches the filesystem write and mode-copy operations for those bytes under the same reached-I/O premise. The source profile continues to require two distinct effective originals. This comparison uses the earlier bounded object profile; the independently extended sized-object proof has its own source and inventory. [Whole theorem](source/SelectedPublic.lean) · [Reached command](source/Swap.lean) · [Proof-consuming byte writer](source/WriteSelected.lean)

## Admission and stage controls

Separate proofs connect the two public qualifiers through one identical resource definition over original bytes. The original admission implies that resource, and the resource implies experimental admission. This is an all-input inclusion for the literal swap. Both programs admitted the two original fixtures and two pointer-alias controls. Both refused the overlapping NOTE control. These observations give no strict expansion of the source classifier. The comparative proofs and testing drivers add 81 and 24 physical lines respectively outside the selected theorem cone. [Paired proofs and all ten evaluations](../../../../needed-publication-domain/README.md)

An injected first candidate derived from an already edited versioned file can be relabeled so the named-section cache query fails. The genuine production joint planner then supplies a cache-free replacement from the untouched source, and the experimental publication stage writes it. Making that fallback unavailable or cache-unsafe retains the first error and destination sentinel. The registered ordinary command has yet to generate that relabeled first candidate. A source combining a cache marker and inaccessible VERSYM fails during earlier version election. Moving the cache precheck before that election changes the actual diagnostic. [Publication replay and native comparisons](../cache-publication-retry/README.md) · [Original CLI order](../cache-publication-order/README.md)

## Cost

| Actual compiler-selected source cone | Original modules / physical / nonblank | Experimental modules / physical / nonblank |
| --- | --- | --- |
| Production Main | 85 / 25,132 / 22,505 | 85 / 25,148 / 22,519 |
| Research portion of the public theorem | 51 / 3,006 / 2,733 | 45 / 2,808 / 2,559 |
| Complete public theorem | 136 / 28,138 / 25,238 | 130 / 27,956 / 25,078 |
| Complete proof-consuming byte writer | 137 / 28,144 / 25,244 | 131 / 27,963 / 25,085 |

Nine original modules leave the public theorem. They include the reconstruction of the earlier stored output, repair footprints and possible winners. Three enter, including a 103-line file that also contains all-input compatibility proofs. Changes in the remaining modules are charged. The 182-line reduction is 0.65% of the full theorem. Comparison tools, archived controls and old executable proofs still exist. No reduction in the selected production inventory follows. [Old import graph](../original-occurrence-success-136/cost.json) · [New import graph](cost.json)

## Why a single unchanged-byte law fails on the original publisher

Actual source-qualified files can authorize a mapped DT_VERNEED or DT_VERSYM pointer inside a cache query span. A genuinely executed GNU repair can also change a byte within a NOTE record while preserving the interpreted records and cache absence. Blanket preservation of every byte read is stronger than the observable. The production NOTE parser supports a finer equation per selected area: cache absence is equivalent to absence of the Nix owner/type pair from its decoded records. Lifting that equation to all original writer alternatives still needs the correspondence between runtime NOTE areas and their per-world views, along with preservation of the static metadata selecting the named section. A separate genuine source-pair counterexample preserves runtime role meanings but changes the cache query solely by relabeling a section. Its construction changes the section names directly. The production search did not produce it. [Named-section counterexample](../original-occurrence-success-136/cache-distinction/README.md) · [Cache-area equation and three source controls](../../../../runtime-relocation-origin/implicit/needed-priority-cache-ablation/README.md) · [Real earlier-winner search](../cache-provider-alias/README.md)

## Reproduction

Use a separate checkout with the repository's pinned Lean 4.29.1 and Lake dependencies available. The original source archive and fixtures are read from the sibling original-occurrence packages. The test validates the experimental Lean source tree and every selected source digest, compiles the research modules in a fresh directory, runs leanchecker, and compares the certified outputs with the native command. The native executable digest is provenance. Matching source inputs and exact output bytes are required for replay.

```sh
packet=$(realpath research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/cache-publication-choice)
git worktree add --detach "$work" 136f2c8e
git -C "$work" apply "$packet/candidate.patch"
git -C "$work" add lean/Patchelf/CLI/Flags.lean
git -C "$work" commit -m 'Reproduce publication-choice trial'
(cd "$work/lean" && "$sdk/lake" build patchelf)
python3 "$packet/replay.py" --product "$work" --sdk "$sdk" --exe "$work/lean/.lake/build/bin/patchelf" --out "$results"
```

Here `sdk` is the SDK bin directory. The inputs `work` and `results` designate new directories. The clean replay rebuilt all 46 research modules against 85 selected production modules, checked the public witness with leanchecker, and compared both actual published outputs. Four changed byte positions on the first file produce `85a0ebc2`; five on the versioned file produce `64180b4a`. All three qualifier refusals preserved a pre-existing destination. A separate initial one-off runner failed because it redeclared the production `main`; the portable replay invokes the named witness using `#eval`. [Replayed values and diagnostics](replay-results.json) · [Build bindings](compilation.json.gz)

The measured trial used isolated commit `3b4421e555b2b22be9f52d69460d98858071be06` and tree `2acd94384e31bd12bf552ddeda1fb057c637bccd`.
