# A live decoded hash must occur in its backing file

`LiveNameInfix.file_contains` is a universal theorem about the actual production
`StringTable.lookup`, not a replacement string interpretation. If a successful
lookup in `Span.bytes file` returns `name`, every core `List.IsInfix` byte string
inside `name` is an infix of `file.data.toList`. `retained_contains` applies this
to each file's own pool and index, so the pool may move. A registered 32-byte
ASCII Nix hash is a specialization of this stronger arbitrary-byte theorem.

The proof follows the actual recursive first-NUL lookup to its returned
`ByteArray.extract`, then reuses core extract/take/drop and infix transitivity.
No Mathlib import, alternate decoder, global scanner semantics, or target-check
qualification is introduced. The file embedding is the actual `Span.bytes`
extract. It even holds for a clipped span; the executable consumer additionally
checks the linked pool's kind and full file bounds.

`LinkedNames.lean` reopens the actual ELF view, elects each SHT_DYNSYM's numeric
linked STRTAB, reads the actual `st_name` with the production schema, and calls
production lookup. Each detected hash-bearing name consumes `file_contains`
with that exact lookup equation and an extract-derived infix proof. It does not
supply a guessed name or unrelated pool. NoName is skipped; nonzero empty names
are real lookups. This is a finite consumer of the theorem, not a writer proof.

The whole/suffix sources, their staged edit outputs and their eff4 normal
outputs all replay. Whole retains one live name containing the hash at file444;
suffix's live name is only `path`, although the residual raw hash occurs at456.
After the staged path edit, changing just its first `w` to `x` removes that exact raw
hash in both controls. Actual full `pathNameRoles` (declared/runtime symbol names
and ordered dynamic strings) is unchanged for suffix, changed for whole.
This checks registered observations; it does not enumerate unknown consumers.

Consequently complete erasure of this hash conflicts with retaining the whole
name under this reader. Preserving the name cannot coexist with a file-wide
"hash absent" request. Raw hash presence alone does not imply such a live
reference. Nix's actual registration/scanning rules, dependencies outside these
readers, loader behavior and successful writer admission are separate claims.
No native execution, product build or global Nix guarantee is included here.

Replay using the established eff4 product tree and six pinned input files:

```sh
python3 replay.py --lean /SDK/bin/lean --parent /EFF4/repo/lean \
  --fixtures /WHOLE-SUFFIX --out /NEW/OUT
```

The four additive leaves compile strictly with production4.29.1 and standard
axioms only. All project source/artifact identities in the compact index are
checked. The replay reuses the established parent, not a new full parent
compilation-binding audit. Generated `report.json` separates the reusable proof,
consumer diagnostics, support, full import cones and external/meta imports.
