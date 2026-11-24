# Flags on the unchanged field codec

The ordinary stopped-table reader decodes **any** pair of natural numbers written by the ordinary encoder, modulo `256^w` in each component. Here `w` is the ELF class width, four or eight bytes. The proof covers both byte orders. It unfolds the two bounded traversals, uses the core array indexing laws and `Nat.shiftRight_eq_div_pow`, and discharges the resulting integer arithmetic with `omega`. The FLAGS_1 corollary uses `Nat.or_lt_two_pow` to show enabling NODEFLIB still fits if the original operand fits. For example, at width four an unbounded value of 4294967296 decodes as zero. [Kernel proof](OriginalFlagWire.lean) · [Actual reader](../../../editor/Editor/Dynamic.lean) · [Actual codec](../../../editor/Editor/Header.lean)

The proof-only change to the existing file certificate checks two original resources. Its original tag bytes equal the ordinary encoding of FLAGS_1, and the original operand is representable. The source election already proves the tag is FLAGS_1 using `List.findIdx?_eq_some_iff_getElem`. These facts derive the former local read of the original tag joined to the *proposed* operand. All other original guards and the reached argv theorem stay the same. Equality of these two source domains in both directions would additionally require the converse for arbitrary original byte sequences. [Source theorem delta](original-flag.patch) · [Reached argv theorem](../package-options/FlagFile.lean)

The four standard linked inputs qualify, all four ineffective-last duplicates refuse, and the declared one-byte objects give pass/refuse/pass at offsets 0/1/2 of the operand. The installed AArch64 `/usr/bin/true` qualifies at index 22 with original FLAGS_1 value 134217729. These equal outcomes are fixture evidence for the new criterion. [Source fixtures, command and final bytes](../package-options/flags-proof.md)

Runtime remains 3,215 physical Lean lines. The changed proof module is 351 lines and the codec theorem adds 43, compared with the original 352. At the reached file theorem this buys an all-values law for **42 more maintained lines**. The prior six-line two-value lemma is subsumed and its old declaration is removed in the comparison. Restoring its name as an API would also cost its wrapper. The shared 202 lines for the flag and cache file actions and the 21-line version-word law give a matched total of **3,832 versus 3,790**. No new runtime dependency is involved. [Previously selected cost](../resolution-note/repeat/README.md) · [Previous finite lemma and source domain](../../../editor/Editor/DynamicPrefixProof.lean)

## Replay

Use Bash from this repository's root with Lean 4.29.1 on PATH. Build the editor and its proof module from the baseline `343ab7525` in a separate checkout, then set `library` to that checkout's absolute `editor/.lake/build/lib/lean` path. Set `batteries` to a local Batteries Git checkout containing the revision below.

```bash
repo=$PWD
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
mkdir -p "$work/Editor" "$work/Batteries/Tactic"
for f in "$library"/Editor/*; do
  case "${f##*/}" in DynamicPrefixProof.*) continue;; esac
  ln -s "$f" "$work/Editor/"
done
packet="$repo/research/compact-editor/field-codec"
cp "$packet/OriginalFlagWire.lean" "$work/"
cd "$work"
git -C "$repo" show 343ab7525:editor/Editor/DynamicPrefixProof.lean > Editor/DynamicPrefixProof.lean
patch -p1 < "$packet/original-flag.patch"
git -C "$repo" show 343ab7525:research/compact-editor/resolution-note/repeat/OneInput.lean > OneInput.lean
git -C "$repo" show 343ab7525:research/compact-editor/package-options/FlagFile.lean > FlagFile.lean
git -C "$batteries" show 756e3321fd3b02a85ffda19fef789916223e578c:Batteries/Tactic/OpenPrivate.lean > Batteries/Tactic/OpenPrivate.lean
export LEAN_PATH="$work:$library"
for m in OriginalFlagWire Editor/DynamicPrefixProof Batteries/Tactic/OpenPrivate OneInput FlagFile; do
  lean -DwarningAsError=true -DmaxHeartbeats=200000 -o "$m.olean" "$m.lean"
done
leanchecker --fresh FlagFile
```
