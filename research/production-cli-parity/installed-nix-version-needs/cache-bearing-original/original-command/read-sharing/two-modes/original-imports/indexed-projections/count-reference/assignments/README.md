# Surviving section rows in the actual assignment producer

`AssignMember.assignments_member` connects an original surviving SHT ordinal and actual `compactRow` outcome to membership of its physical word in **actual `OriginalGeometry.assignments`**, after every subsequent symbol-row write. It does not construct a shadow assignment list. Runtime definitions are unchanged.

The source inputs are original ordinal `i < e.sections.size`, `i ≠ removed`, the per-row `compactRow` equation, and the proposed word's ordinary file bound. The remaining `assignments = .ok final` hypothesis is a successful-result producer fact: existing `Ready.words` is intended to supply it. This packet does **not** redefine source applicability by that hypothesis or independently prove overall useful-source success. The later Ready/public source-reverse is owned separately.

`SectionMember.sectionRows_member` uses pinned **Std.Do.Spec.forIn_range** (Lean4.29.1 `Std/Do/Triple/SpecLemmas.lean:843`) with the prefix invariant “if the selected ordinal has occurred, its word is in the accumulated list.” The exception postcondition is True: this proves membership on a successful loop, not totality. `sectionRows_verneed` composes the preceding actual VERNEED count/link theorem, deriving push fit from the original whole-SHT bound and the 64-byte row size. It preserves original count and ranked numeric link. An invalid numeric link still needs an independent STRTAB binding for actual semantic success.

`SymbolMember.symbolRows_member` uses the existing `LayoutTransfer.symbol_transfer`: lift the accumulator to a subtype carrying membership, lift `put` by its existing cons-or-identity behavior, and forget the proof. No second nested loop induction is added. The exact existing LayoutTransfer source differs only by removing `private` from program_transfer, section_transfer, and symbol_transfer (the first two are shared with the independently owned header proof). All bodies are unchanged.

The final assignment lemma unfolds the actual original header/program/section/symbol phase sequencing. Membership survives later writes even with duplicate or partially overlapping spans; no disjointness is required. Membership **does not** prove the final emitted row agrees: the actual combined `Licensed` resource and `emit_word` must discharge overlap agreement. No native or public command success is inferred here.

## Verification and cost

The immutable f8 production source is f8fa943310f877a8752c96dbe7a520b27d9ce32e. The 35-module selected OriginalGeometry/CacheProjection union was rehydrated and freshly compiled with every source and registered compilation binding checked through the archived d161 route. Five research modules (including the earlier unchanged CompactNeed) were compiled against that one coherent subset. All final proof leaves compile strictly and `leanchecker AssignMember` passes, standard three axioms only. No native build or worktree was created.

Full selected project cone, including the meta SchemaDSL import: **40 modules /15,774 physical /14,188 nonblank lines**. Of these, 35 existing modules cost15,386/13,816; existing LayoutTransfer121 plus prior CompactNeed78 are charged. The three new proof files cost189 physical lines (105+32+52). The separate executable control is18 lines. No shipping code or old proof is retired, and no concision gain is claimed. SDK sources are separately pinned Lean4.29.1, not charged as project source.

The four regenerated original controls—clear count39, flagged count39, wrong-kind numeric link, and surviving STRTAB42→41—each execute actual geometry and actual assignments and find the exact selected row word in the final list. The flagged control still changes count39→38; membership does not erase that prior semantic failure. Wrong-kind still does not establish STRTAB meaning. The earlier producer packet contains those distinctions and immutable fixture hashes.

The attempted nested mvcgen proof was abandoned before acceptance in favor of the existing state-transfer theorem. An initial control could not synthesize Decidable for Span membership; the final executable uses explicit position/length/payload comparisons. Neither failure is treated as a passing result. The first AssignMember reductions selected the wrong conditional branch; final exact source and kernel are recorded.

## Replay and integration

Run `python3 replay.py --repo <rebased Git checkout> --sdk <Lean4.29.1 SDK>`. One automatically removed temporary subset restores the35 modules, recompiles the five exact proof sources and control, checks the kernel, and regenerates/runs four originals. The previous `producer/CompactNeed.lean` is reused from commit95bb85e0; it is not duplicated here. The replay script was syntax-checked; the included logs are from the single actual restored-subset build and controls, not a second full replay.

Do not combine the exported LayoutTransfer facet with an old upper Ready facet that imported the private version: rebuild its full source-reverse. That coordinated upper rebuild is deliberately outside this lower packet. All local scratch is retired after bounded read leases release.

Root checked the WP interface on Lean 4.29.1 and 4.36.0-rc2. The pinned writer uses Std.Legacy.Range for its bounded loop, so Std.Do.Spec.forIn_range applies directly. The bridge for Except allows arbitrary errors and constrains a successful value. The actual assignment result supplies the successful execution in this proof. Removing only the generated instance helper from the existing simplifier invocation fails on the production SDK. The two equations below compiled under warnings-as-errors on both SDKs. No compiler-generated declaration name is needed.

```lean
  cases x with
  | error e => change (P → True) ↔ _; simp
  | ok v => change (P → Q v) ↔ _; simp
```
