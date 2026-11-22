# Lean release, branch and actual reader/WP comparison — 2026-11-19

Lean 4.37.0-rc1 shares the repeated success continuation in the fitted ELF branch: the controlled trial has two verification conditions instead of three. The experiment uses opaque ELF leaf operations. Production remains on 4.29.1. [Pinned comparison and kernel replay](../vcgen-foreign-fitting-437rc1/README.md).


This source-pinned review makes the current release/branch delta portable without copying the large local historical ledger. It also tests one concrete library application in the actual ELF reader. It does not select a new compiler or complete ELF semantics, public useful insertion or upstream parity.

## Release and branch scope

The owner rechecked official metadata and refs for **138 ordinary releases: 49 stable and 89 release candidates**. All 137 previously captured tag commits match. One release body changed: v4.36.0 was empty at the earlier capture and now points to its notes. The old capture remains historical evidence. The additional v4.37.0-rc1 tag is pinned to `0b77e12952ad39077d80d8bd6b66d601f225c321`. The [4.37 manual page](https://lean-lang.org/doc/reference/latest/releases/v4.37.0/) identified itself as RC1 at this capture; its URL does not establish a stable release. See [138 tag/body pins and original release URLs](release-tag-pins.json) and [source/ref review](release-branch-review.json).

This was a metadata/hash refresh and a targeted API application, not another independent reading of every release-note body or an exhaustive API adequacy result. The ELF proof replay still uses Lean 4.36.0-rc2 SDK `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` and mathlib `25af27fb7047bced697eba2c9c7932584be12c21`. No 4.37 ELF build is claimed. Current notes about attaching already-proved frame rules do not prove byte support, aliases or exception-channel rules automatically.

At captured rebased commit `1de6e3c`, the numbered language assessment and full historical coverage ledger were local files, while the prior-art report was tracked. This package preserves their hashes and the new compact delta. The branch inventory pins the formalization, pure-IR, parity and rebased refs separately. Its parity-branch SchemaDSL file is 1,218 physical lines at the cited commit; the roughly 670-line infrastructure estimate is historical, not its current file count. These counts do not select an architecture. To check a branch source pin, use `git show COMMIT:PATH | sha256sum` with the exact commit/path in the review JSON.

On November 21 the 138 remote tag-to-commit bindings still matched the recorded list exactly. The user's Lean checkout now also has the v4.37.0-rc1 tag. The source diff against v4.36.0 distinguishes two mechanisms worth testing on a branching command proof. The newer VC generator has explicit join-point rules, and the older do-tactic avoids substituting a shared continuation into every branch while preparing an unfold equation. A measured improvement on the actual flag dispatcher would still require a matched compile. [New VCGen join-point handling](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Elab/Tactic/VCGen/JoinPoint.lean) · [Do-tactic equation preparation](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Elab/Tactic/Do/Attr.lean#L541-L555) · [Current 4.29.1 traced ELF reader experiment](../../production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/reader-source/query-algebra/README.md).

## Actual reader experiment and decision

[ReaderWp](sources/ReaderWp.lean) assembles the actual `runtimeEntries` reader from successful primitive read equations, including the actual Except error channel. The trial substitutes this helper inside the actual [emitted-reader producer](sources/TypedRuntimeEntriesWp.lean), then compiles the unchanged conclusion of the [source-conditioned public runtime-meaning theorem](sources/SourceRuntimeEntriesWp.lean). It adds no ELF precondition. The original [RuntimeEntryMeaning source](RuntimeEntryMeaning-original.lean.txt) is preserved byte-for-byte for comparison.

The existing reader assembly is **6 physical / 6 nonblank lines**; the WP rival is **14 / 14**, plus the helper's **28 / 25**. All three trial modules total **208 / 201**, including the producer and final consumer. This is an unselected comparison: the existing direct simplification proof wins here. It is not a concision or production-retirement result. Exact per-module costs, imports, source hashes, rejected attempts and limits are in [the comparison](wp-reader-comparison.json). An earlier successful-return-only observation rule did not establish computation success; the present error postcondition retains the impossible equality of an error with the required successful result.

The package replay freshly compiled all three modules on the established consistent 212-module parent, audited all 26 owned declarations with only standard axioms, and rejected the preserved failed proof. See [actual replay result](evidence/portable-replay.json), [negative compiler output](evidence/portable-negative.log), and the original failed attempts under `evidence/failed/`. These are proof/elaboration negative controls, not ELF counterexamples. No generated object or olean is shipped.

## Reproduce

First build the verified 212-module parent using the [named-path-discovery package](../../dynamic-path-window/insertion/placement/comparison/named-path-discovery/README.md). Then run from this directory:

```sh
python3 replay.py --build /absolute/path/to/verified212/successor \
  --lake /absolute/path/to/pinned-sdk/bin/lake \
  --mathlib /absolute/path/to/pinned-mathlib
```

The runner checks the parent result, all 212 artifact hashes and source selections, exact SDK/mathlib identities, fresh default-200k compilation, warning-free standard-axiom audits and the negative control. It writes a fresh temporary report. It does not fetch mutable release metadata or execute an ELF. [sources.json](sources.json) pins the three selected trial sources; [package-manifest.json](package-manifest.json) pins every packaged file except itself.

The next controlling obligation remains useful source conditions implying actual target Boundary and retained/context observations, then success of the actual certified public insertion. Production CLI parity and wider ABI/loader semantics remain separate work.

The November 22 file-cleanup comparison exposed an API missing from the release inventory. Searching the implementation of the actual requested relation found a core decidable instance for list infix in `v4.30.0-rc1` and every tested later source tag. The introducing pull request was marked `changelog-no`. The module containing the executable masked-byte choice and its exact existence theorem takes 16 lines on 4.36.0-rc2; the same module fails instance synthesis on 4.29.1. The Mathlib 4.29.1 declaration has different VM and native stack behavior on the actual archives. [Declaration in the first RC](https://github.com/leanprover/lean4/blob/v4.30.0-rc1/src/Init/Data/List/Sublist.lean#L1322-L1323) · [Upstream changelog decision](https://github.com/leanprover/lean4/pull/12961) · [Direct comparison and replay](../../denotation/page-tail/soname/mixed/ordered-cuts/declared-storage/operation-retention/typed-add/defined-pool/combined-publication/terminal-load/bootstrap/alternative-winner/fitted-bits/nix-reference/package-observer/one-byte/README.md#which-definition-should-express-the-file-meaning).
