# Parametric Functor comparison on the actual dependency action

The tested generic representation is correct, but it does not justify a production migration. The existing concrete action remains preferable for this caller. The candidate changes no production source or accepted source family and removes no reader pass.

`Trial.lean` imports the actual `34c0d7c8` normal dependency implementation, whose donor is `245578b1`. It parameterizes the provider field of `Request` and `Binding`, supplies core `Functor` and `LawfulFunctor` instances, distinguishes fixed from subject dynamic strings, and converts back to the actual production observation. `meaning_exact` proves equality with the actual `Source.meaning` for every source and request. `check_exact` proves equality with actual `MappedRequirements.checkElected` for all inputs, including full errors. This is the checker used by normal `NeededReplacement`/`NeededSpelling`, not a second ELF reader. The candidate uses the same decoded source and target election.

The actual Lean 4.29.1 compiler rejects `deriving Functor, LawfulFunctor`: there is no registered core `Functor` deriving handler. The classes and their laws do work; the candidate's manual instances compile, and all three `LawfulFunctor` instances audit without axioms. The proof bridge uses only `propext` and `Quot.sound`. Mathlib supplies deriving handlers in `Mathlib/Tactic/DeriveTraversable.lean` at pinned commit `5e932f97`; those source registrations were inspected, not added or built here. No extra dependency is justified by this result.

| Matched source scope | Physical lines |
| --- | ---: |
| Existing concrete Request/Binding renamers | 5 |
| Existing separate identity/composition proofs for those renamers | 14 |
| Generic core Functor/LawfulFunctor instances for those two types | 18 |
| Candidate fixed/subject row representation and operations | 19 |
| Candidate compatibility conversions | 10 |
| Complete additive candidate, including actual meaning/check bridge | 111 |

The first three rows offer only a one-line difference in a narrow maps-and-laws slice. They are not a measured production reduction. Compatibility conversions and fixed-field construction remain charged. The actual all-kept source union of the existing command plus candidate is 85 project modules and 25,207 physical lines, versus 84 and 25,096 before it; external Cli remains two files/1,778 lines. Counts include meta-imported source such as SchemaDSL, not just ordinary imports. They are compiler-derived source inventories, not binary size or a new full binding audit. No module is retired. Detailed hashes and nonblank counts are in `cost.json` and the compressed compiler source roster.

Functor laws organize identity and composition **after decoding**. They do not prove that actual slot construction, reverse lookup, binding eligibility and byte-rooted election commute with the requested substitution. The existing factorization proof still supplies those correspondences. Replacing it with `map_map` alone would omit the controlling reader-to-action law.

Three actual i386 files, including a versioned-provider executable, pass candidate/actual meaning and full checker comparison. A concrete field discriminator maps the same bytes differently according to their role: NEEDED/provider text changes, SONAME and auxiliary version names stay fixed, and hash/hidden fields are retained. Mapping every ByteArray would change `VER_1` to `BROKEN` in an auxiliary name and implement a different operation. Being a lawful mapping is insufficient to choose the intended fields.

Replay against the established parent's built imports with explicit file inputs:

```sh
python3 replay.py --lean "$LEAN" --imports "$PARENT_IMPORTS" --out "$FRESH_OUT" \
  --input "$VERSIONED_ELF" --input "$ORDINARY_ELF"
```

The exact three-case source hashes and output are in `verification.json`; the packaged script was also run from outside its directory with a spaced fresh output path. `count.py --parent "$PARENT_LEAN" --lean "$LEAN" --trial Trial.lean --out "$COST_JSON"` recomputes the complete existing command/source union using recursive compiler `--deps`, including the external Cli search path. Original failed deriving, proof, control and counter attempts are explicitly distinguished from the final verified result. No full native rebuild, runtime speedup or broader loader adequacy is claimed.
