# Replacing several dependency occurrences with one spelling

The current public proof reads each numeric operand and both names from the finite source bytes and proposed writes that determine it. This removes 115 lines and one imported module across the command and its three file proofs. The table below records the earlier cost of grouping alone. [Selected proofs and build instructions](common-read/distribution/README.md) · [Inclusion theorem and matched measurements](common-read/README.md)

When several original NEEDED occurrences request the same runtime and section-linked names, a single string allocation can satisfy all of them. Each occurrence still owns an index word. The ordered dependency list in the result includes each occurrence, including duplicates. The experimental realization uses the common runtime and linked table extents, the common index width and the requested pair of names. It encodes the index at every elected word and writes the linked spelling and terminating NUL once. The same byte license covers the union of these assignments and all subscribed reads. Lean's existing membership laws allow the two-table decoding theorem to apply to every assigned word. [Executable change from the singleton](group.patch) · [All-member decoding law](GroupChoice.lean) · [Lean core list laws](https://github.com/leanprover/lean4/blob/v4.29.1/src/Init/Data/List/Lemmas.lean)

The previous stored realization retains priority on its proved source domain. An earlier successful assignment provides an eligible stored index for each changed occurrence. The new branch requires at least one changed member with no eligible stored index. `List.any_eq_true` exposes that member and permits a direct contradiction with the old source theorem. Other conflicts between individually feasible fields can also prevent a joint assignment. This guard is a sufficient condition for trying the new representation. [Source-priority law](priority.patch)

On a GNU executable with two active NEEDED occurrences at the same source index 200, a linked-only rename appends `:x` to the original linked spelling. The group writes just two new nonzero bytes. On a two-sided rename, the same runtime and linked spellings can instead be elected at 456. The two index words then both change, and the source's enrolled low byte stays 200. In a preliminary version each changed member had to lack a stored index. This incorrectly refused the second operation. With the first NEEDED low byte subscribed, the two individual old choices are `none` at file offset 64976 and `some 224` at 65392. The corrected group can satisfy both at 456. [Discriminator](Existing.lean) · [Rejected guard relative to the corrected source](all-missing.patch) · [Original and actual public files](controls.jsonl)

| Requested placement | Retained consumer | Grouped registered command and original-file certificate |
| --- | --- | --- |
| 200, linked name changes | RUNPATH at 0 or 213 | Both succeed |
| 200, linked name changes | RUNPATH at 200 or its original terminator at 211 | Both refuse |
| 456, both names change | RUNPATH at 200 or 469 | Both succeed |
| 456, both names change | Linked RUNPATH observes the empty string at 456 | Both refuse |
| 456, both names change | Third original symbol observes byte 1 of the second index word | Both refuse |

The eight combinations of source and request use seven distinct source files. Each source runs its private provider before the edit. The four distinct published files pass the same workload. The four refused operations preserve the destination sentinel. A ninth command repeats an old dependency name with a different first replacement. The parser keeps the last mapping and yields the same grouped output for both commands. The source certificate receives the exact same parsed argument list as the registered command. The old singleton action refuses all nine requests. The prior 18-input singleton RUNPATH sweep has identical statuses, diagnostics and complete files on the grouped editor. [Actual registered command, original-file certificate, object subscriptions and separate destinations](cases.py) · [Original-source proof probe](SourceCase.lean) · [Singleton sweep](../overlap.py)

For every successful singleton offer, the source selection theorem proves the grouped offer has the same original field, lookup tables, registered windows and requested observations. A singleton has the same ordered assignments by reduction. It follows that every successful former private file preparation yields exactly the same bytes and optional result in the grouped command. The comparison checks the previous implementation with only its namespace changed and authenticates the original file-preparation body. The three semantic proof obligations in this comparison have only standard axioms. [All-input proofs](SingletonChoice.lean) · [Comparison construction](comparison.py) · [Axiom results](comparison-audit.log)

| Actual compiled roots | Singleton modules / physical lines / edges | Group modules / physical lines / edges |
| --- | --- | --- |
| Ordinary command | 148 / 35,037 / 349 | 148 / 35,043 / 349 |
| Command and the two former cache cases | 204 / 38,578 / 450 | 204 / 38,580 / 450 |
| Command and original-file spelling theorem | 222 / 39,810 / 480 | 222 / 39,812 / 480 |
| Command and all three public file theorems | 237 / 40,549 / 513 | 237 / 40,551 / 513 |

The product adds six lines. The stored-priority proof removes four. These equalities compare the same caller and proof roots, with four newly accepted examples. The extra 107-line equivalence comparison, its 81-line historical reference under another namespace, and the 29-line group-member theorem are separate comparison clients. This result supplies a bounded increase in coverage. Whole-program concision and general allocation for heterogeneous requested names and tables remain open. [Source and facet changes in the 27 affected modules](bindings-delta.json.gz) · [Matched measurements](cost.json) · [Parent source and compiler graph](../publication/bindings.json.gz)

The bare Lean reverse build and the clean Lake native build share all 237 source files and the same import graph. Their three changed product modules have different serialized interfaces. In a six-compilation control, adding only Lake's package identity `patchelf` to the module setup reproduced the Lake public, private and server hashes for all three. Omitting it reproduced the bare hashes. All three IR files remained byte-identical. Keep each interface set bound to its own build. [Two compiler configurations and exact facet digests](package-identity.json)

For replay, `SDK` is the Lean 4.29.1 bin directory, `LEAN` is the singleton's source directory containing `Patchelf/`, and `PARENT` is its verified joint proof and product library. Use an empty `WORK` under a private directory. The verifier checks the complete original source and facet identities, recompiles every affected reverse dependent and compares the actual compiler-resolved imports. The standard-axiom audit imports the three public roots together.

```sh
python3 -B bind.py "$SDK" "$LEAN" "$PARENT" "$WORK" "$RECEIPT"
python3 -B cases.py "$SDK/lean" "$PARENT" "$WORK" --check-proof
python3 -B comparison.py "$SDK" "$LEAN" "$WORK"
# Also compare a separately compiled registered FileRun entry
python3 -B cases.py "$SDK/lean" "$PARENT" "$WORK" --check-proof --registered "$FILE_RUN"
```

## Buildable source and independent checks

The Git bundle reconstructs commit `6fff451b0376ee9be4c33b5ba6a6ed4fc632bb61` from upstream master `2b4b49d36b62690860414dd127f567be4f1f3208` alone. All 308 tracked project inputs under `lean/` and `version` matched the tree used for the native build. The original C++ subtree still has upstream's tree identity. [Bundle](candidate.bundle) · [Source, compiler and package identities](verification.json)

```sh
bundle=$(realpath candidate.bundle)
git init lean-patchelf
cd lean-patchelf
git fetch --depth=1 https://github.com/NixOS/patchelf.git 2b4b49d36b62690860414dd127f567be4f1f3208
git fetch "$bundle" refs/heads/lean-package-editor
git switch --detach FETCH_HEAD
cd lean
lake build patchelf
```

The independent build links both the ordinary native shell and the registered package entry. The latter matches all 18 earlier string placements, and the native and VM entries agree with the source qualification on nine grouped invocations. Five succeed and four preserve the destination on refusal. An argument is repeated in one of the five successes. The ordinary shell and installed-package comparisons also reproduce the earlier outcomes. [Complete native enrolled cases](registered-native.jsonl) · [Suite and skips](suite.json.gz) · [Installed package results](installed.json.gz) · [Upstream and ordinary Lean comparison](upstream.log)

We built the full three-file-theorem graph a second way. The 89 research modules were compiled from source against the clean Lake product. Comparing with the direct-compiler build initially disagreed on nine interface files in three product modules. Repeating the same three elaborations with and without the compiler's package name reproduces both sets of hashes. The three intermediate representations agree. The full comparison now records both builds and checks the named-package artifacts used by the executable. [Clean proof build](fresh.py) · [Controlled compiler comparison](lake-facets.py) · [Lake facet hashes](lake-facets.json)
