# Recovering the two MIPS proof source graphs

The selected F400 growing-path proof and the same-spelling proofs use the canonical research and product histories. Fetch the research branch and the frozen integration tag from the local repository containing both. The integration tag identifies the historical product commit used by the comparisons.

```sh
git fetch --no-tags /absolute/path/to/original/patchelf \
  +refs/heads/audit/lean-rebased-upstream:refs/remotes/local-patchelf/research \
  +refs/tags/integration/lean-elf:refs/remotes/local-patchelf/product
git switch --detach refs/remotes/local-patchelf/research
git merge-base --is-ancestor f400bea0a4eff246562695bfc26b4ea419da0b17 refs/remotes/local-patchelf/product
```

The previous checkout at research `8d7683ef2` and product `f400bea0` had 35,856 distinct reachable objects. The growing replay requested the occupied fixture through archive-only `73ea49ca`, although the identical gzip blob already belonged to research. Across the growing, base virtual, retained-role and version-guard inputs, five historical commit names were absent. The repaired lookup table contains 30 distinct former commit/path pairs for 27 distinct file contents. Historical source packets had originally held ten proof inputs outside the reachable object set. Adding the object-support and relocation packets at `919785619` recovered eight. Two historical variants of `StableView.lean` and `VirtualRole.lean` are preserved under `retained-roles/source`. Their names match files in another directory with different bytes. Both participate in the selected proof.

The [input table](portable-sources.tsv) records each old revision, old path, blob identity and replacement. A replacement marked `HEAD` is relative to the research checkout. To verify the exact subset from there:

```sh
table=$(git ls-files '*/same-spelling-mode/virtual-readback/portable-sources.tsv')
tail -n +2 "$table" | (
  while IFS="$(printf '\t')" read -r old original blob revision path; do
    test "$(git rev-parse --verify "$revision:$path")" = "$blob" || exit 1
  done
)
```

A local two-ref, tree-filtered Git fetch into an empty receiver reproduced all repaired input lookups while none of the five historical commit objects existed there. The source-input check staged 53 F400 product modules, all three historical named leaves, the recovered allocator source and both package fixtures for the growing replay. It verified the complete 64-source virtual and 68-source retained graphs, then executed the version-guard replay's own fixture generator and patch staging. The 117 legacy, 93 resolved and 92 slim source hashes matched their ledgers and all thirteen fixture hashes matched in each profile. This check stops before the Lean compiler and covers Git recovery only. The full proof has separate SDK and compilation requirements. [Growing proof replay](../../residual-consumers/backing-insertion/source-geometry/field-image/public-realization/selected-meaning/both-modes/README.md) · [Version proof replay](version-guards/README.md)
