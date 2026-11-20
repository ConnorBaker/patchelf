# From an original i386 ELF to publication of a simultaneous swap

On production commit `136f2c8e461b22a8275034195a53af0cce08396a`, Lean proves success of the normal two-option command on an original-source family containing the versioned and unversioned split-pool fixtures. Its conclusion describes whichever successful layout production chooses. The theorem also proves equality to the reached file-publication action, including its handling of filesystem errors. [Theorem and executable qualifier](source/Public136.lean) · [previous public theorem](../original-occurrence-success/README.md)

```sh
patchelf --replace-needed libchoice.so other.so --replace-needed other.so libchoice.so \
  --output published.elf input.elf
```

The equation uses actual production role election on both files. Given `elect src = ok (some before)`, there is a successful output with `elect out = ok (some after)` and

```lean
(applyRename swap (before.meaning []) == after.meaning []) = true
```

Equality here is the comparator exercised by production. The action renames originally selected dependency and GNU provider names once, using the processed options. The tuple also contains file- and memory-associated object data, ordered tagged names, version requirements and definitions, symbol exports and version bindings. The theorem separately gives exact equality for the linked owners and auxiliaries, and success for retained relocation/NOTE-operand checks. On the two fixtures, indices 31 and 42 represent the same requested provider in different string pools. [Production observation](../../../../../../lean/Patchelf/Elf/MappedRequirements.lean) · [semantic action](../action/object-projection/FactorAction.lean) · [fixture construction](../occurrences.py)

## How source evidence reaches the command

1. Read the original file's actual program roles, linked view, dependency/version/symbol rows and declared objects into a single `Source`. This establishes the source election used by both the planner and the public branch argument. [Original election](source/OriginalOwner.lean)
2. A shared physical word needs one index that decodes to every elected reader's requested name. Compute a sparse schedule from these original occurrences. Use each source reader's windows and the planned words to project the new observations. Reassemble the actual role reader on emitted bytes. The qualifier checks the requested action against that source-derived projection. [Realization](source/OccurrenceSource.lean) · [role projection](source/ProjectFile.lean) · [re-election](source/JointElection.lean)
3. An earlier successful realization already has the requested meaning. If it refuses, the joint schedule supplies a successful realization. The branch theorem proves existence of a correct winner for every page size independently of the earlier winner's exact bytes. [Normal dispatcher](source/SourceChoice.lean)
4. Publication additionally reads the cache on the chosen output. On the admitted sources an earlier output is either the nominal stored-index write or its direct provider-word repair. Both possible schedules and the joint schedule retain the original cache read spans. This supplies the last output-side precondition from source facts. [Possible writes](source/PossibleNominal.lean) · [cache footprints](source/Ranges.lean) · [selection](source/PriorityPublic.lean)

The cache implication has an executable counterexample. Moving the section-name table and renaming the existing `.eh_frame` section to `.note.nixos.ldcache` preserves the role meaning, role notes and checked operands while changing the cache query from success to refusal. This separately constructed file tests the implication. [Control](cache-distinction/)

## Controls and applicability

The unversioned original changes four byte positions and the public output hash begins `85a0ebc2`. The versioned original also changes the provider index at 21924; five positions change and its hash begins `64180b4a`. Both proof writes match actual production. In the corresponding i386 provider world, the original files exit 35 and these exact emitted files exit 88. The named proof harness writes file contents, while the normal command also sets executable permissions. [Byte and provider evidence](../original-occurrence-success/native.json) · [current replay](replay-results.json)

This i386/ELF32 family requires two effective original dependency names and compatible stored string codes. The positive files contain two demanded symbol rows, one nonrelative PLT REL and an empty exercised GNU lookup. Both absent and present VERSYM are covered. The source projection requires an empty selected set of sized defined objects and two admitted mapped symbol rows without object payloads. On a different file with a genuine four-byte object, the production object reader distinguishes a live provider word changing from 8 to 42. Even identity on that file lies outside the empty-object qualifier. A singleton can also succeed through an earlier branch. General process behavior, other ABIs and the broader command domain remain open. [Object controls](object-scope/) · [refusal diagnostics](replay-results.json)

## Cost and reproducibility

The full public theorem imports 85 production modules / 25,132 physical lines and 51 research modules / 3,006 physical lines, for **136 modules / 28,138 physical / 25,238 nonblank**. The executable proof witness adds six physical lines. The pure, layout-independent source-to-dispatch theorem alone needs 2,318 research lines. The reached public theorem adds another 688 across the cache and filesystem publication proof. On the previous production authority EED the full public theorem needed 2,662 research lines. The 136 successor adds 344 research lines and 88 production lines to its full cone, with stronger observed object and symbol semantics. There is no overall concision improvement. [Actual import and line inventory](cost.json)

One source snapshot now drives the planner and computes the requested action. Reconstructing which earlier file edits are possible still repeats projection work solely to license the cache reader. This is a concrete reason to keep semantic actions, independently queryable cache observations and each realization's byte support explicit in future designs. An ablation shortened the nested success inversion for the earlier write range by eight source lines with the same theorem. These changes do not justify dropping the cache obligation. [Range proof](source/Ranges.lean) · [comparison baseline](../original-occurrence-success/cost.json)

Build the normal production executable at the pinned revision with Lean 4.29.1, then run from this directory using fresh output paths:

```sh
python3 replay.py --product "$PRODUCT_CHECKOUT" --sdk "$LEAN_SDK/bin" \
  --exe "$PRODUCT_CHECKOUT/lean/.lake/build/bin/patchelf" --out "$FRESH_REPLAY"
python3 adversarial.py --product "$PRODUCT_CHECKOUT" --sdk "$LEAN_SDK/bin" \
  --build "$FRESH_REPLAY/build" --out "$FRESH_CONTROLS"
```

The first command rebuilds the research graph from verified sources, kernel-checks both entry points, exercises both complete public witnesses, verifies the normal command's exact output bytes and tests three refusals with a pre-existing destination. The supplemental run reproduces the cache and object counterexamples using registered byte changes. It verifies source and result hashes before invoking the actual observers. [Compiler ledger](compilation.json.gz) · [replay results](replay-results.json)
