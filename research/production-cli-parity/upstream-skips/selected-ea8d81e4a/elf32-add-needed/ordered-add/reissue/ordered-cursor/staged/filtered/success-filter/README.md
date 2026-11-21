# Filtering successful linked and mapped dependency reads

The ordered REMOVE proof on a75dad61 can share one traversal law between its
linked and mapped readers. If every original selected row has decoded and a
source row's mask agrees with the decoded name's mask, filtering its indices
then decoding yields the filtered original names. This holds for repeated row
indices and duplicate names. The two readers retain their own address and string
bounds. Applicability, emitted words, diagnostics and command code are unchanged.
[Shared proof and linked caller](Names.lean) · [Mapped caller](FilteredNames.lean)

The success premise matters. On an empty string table, reading offset zero
returns the actual error `invalid dynamic string`. Dropping that row before the
read returns an empty list successfully. The particular linked REMOVE mask
keeps this undecodable NEEDED row, so that concrete mask has a different error
boundary from an arbitrary mask. The matched-domain proof assumes success of
the original traversal and makes no general error-commutation claim.
[Kernel-checked examples](Ablation.lean)

| Current research comparison | Original | Shared proof |
|---|---:|---:|
| Names and FilteredNames, physical lines | 110 | 89 |
| Research plus normal Main, modules | 173 | 173 |
| Physical lines | 35,819 | 35,798 |
| Nonblank lines | 32,168 | 32,147 |
| Direct project imports | 387 | 388 |

This recovers 21 of the 106 physical lines added over the preceding aggregate
comparison. Both callers instantiate the same proof. Their original source
checks and the qualification of retained bytes through the first NUL remain.
The extra direct import makes the reused declaration explicit. All nine
affected modules recompiled on Lean 4.29.1 against the 173-module baseline;
the final Staged kernel checked. Twelve admissions and six refusals reproduced
the previous log exactly. All six original foo/bar command outputs on the
three ordinary inputs matched the qualified bytes. The ordinary writer and
its native suites are unchanged by this proof comparison.
[Receipt](verification.json) · [Exact compiler bindings](nodes.json) ·
[Baseline and complete replay](../README.md)

On 4.36.0-rc2, Batteries characterizes successful Except traversal by Forall₂
and Mathlib transports it across a filter. The original mapped reader only
certifies mask agreement for observed names. The positional Forall₂ constructor
adds the membership witness before applying the filter law. This proof takes six
body lines against nine in the core version; it adds two imports. Mathlib
4.29.1 already has the filter law, but its pinned Batteries revision lacks the
successful traversal equivalence. No dependency is added to the current proof.
[Checked RC proof](MathlibFilter.lean) ·
[Batteries traversal theorem](https://github.com/leanprover-community/batteries/blob/4af7237d146261353907b06a01b6f3fc06cfa067/Batteries/Data/List/Lemmas.lean#L277) ·
[Mathlib filter theorem](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/List/Forall2.lean#L252) ·
[4.29.1 dependency pin](https://github.com/leanprover-community/mathlib4/blob/5e932f97dd25535344f80f9dd8da3aab83df0fe6/lake-manifest.json) ·
[Batteries addition](https://github.com/leanprover-community/batteries/commit/7d582b1508dece342d9bea5327cc0f1843c1b6fa)

Use the parent `staged/replay.py` with `--success-filter` and the same
`--research`, `--sdk-bin` and source-bound `--lower` as the filtered baseline.
The former `--filtered` option still reproduces that baseline independently.
The optional replay switch costs five Python lines outside the Lean counts.
