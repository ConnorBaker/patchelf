# Independent cross-writer observation review

This verifies `ReferencePath` bb320877 and `ReferenceMain` ed0cb621 on the
source-consistent 354-module parent reviewed in 9c6f11a. Two fresh leaves,
18 owned declarations, default 200,000 heartbeats, warning-free, standard axioms
only. The additional query control adds four owned declarations. All 1,065
available artifact binding comparisons have zero mismatches. This is an
incremental verification, not a cold rebuild or verification of a later
PathOrderMeaning extraction. `evidence/preflight-incident.json` records why an
earlier source hash failed before any compiler run and corrects the initial
imprecise status message.

The independent replay accepts eight actual output files: upstream and
production for pristine true, and upstream, production and research for pristine
apt and bluetooth-sendto. The inputs, request bytes, outputs, diagnostics and
hashes are pinned in `evidence/replay.json`. Four additional mutated upstream
outputs are refused by the actual comparator.

The Effect is a declared observation: both actual Boundary readers succeed;
path/nonpath order projection matches the request; Need/Def meanings and
resolved symbol rows agree; actual raw GNU lookup answers agree for every
role-interpreted predicate and query. This is not the earlier full checked
Effect, source-useful transformation success, environment/provider equivalence,
filesystem publication, or a complete ELF/loader specification.

The Effect's raw GNU query equivalence does **not** require empty lookup or an
old checker error. The current executable *sufficient producer* proves that
relation only for one empty bucket and one bloom word. Historical checkedGNU
errors are printed independently by the CLI, not put in requested meaning.

## A negative that is only a producer refusal

The GNU-byte mutant changes exactly the upstream bucket byte at offset 132864
from 0 to 1. Header at 132840 is `(1,1,1,0)` and the bloom word at 132856 is zero.
The actual GNU lookup checks the bloom before following a bucket
(Hash.lean:233–241 in the selected source catalogue). The comparator refuses because its producer
requires bucket `[0]`. This refusal alone does not establish changed semantic
lookup answers.

The independently compiled `RawGNUControl` executes 256 queries (both selected
symbol-name inventories, empty text and `/lib`) under two role contexts. Every
answer on upstream and the mutant is equal and empty. This is a finite
counter-control, not a universal theorem about arbitrary queries or contexts.
`evidence/raw-control.json` pins the files and actual output. In contrast, the
VA-only GNU mutant fails actual unique mapping; the DYNSYM-byte mutant fails
resolved symbol-row equality. The exact diagnostics remain in the replay.

The two comparison sources total 90 physical / 82 nonblank lines. Their CLI
imports 113 modules / 13,399 physical / 12,033 nonblank lines. The 15-line query
control is separate diagnostic code. No production code is retired.

For a supplied consistent build containing ReferencePath, the supplementary
control is portable:

```sh
python3 query-control.py --lake LAKE --mathlib MATHLIB --imports IMPORTS \
  --left UPSTREAM --right BUCKET_MUTANT --out OUTPUT_DIRECTORY
```

It creates a unique result directory and records input hashes, actual Lean
command, exit and output. The source files never execute as ELF programs.
