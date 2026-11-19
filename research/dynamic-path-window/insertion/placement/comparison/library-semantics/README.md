# Testing library formulations at the ELF reader

The mapper theorems characterize the existing file-backed reader. Twelve controls include duplicated LOAD occurrences, partial overlap, adjacent LOADs and zero-width queries. The placement experiment uses the archived original-no-spare and occupied ELF buffers, in that order, and the exact RUNPATH text /example. The buffers have the same ordered DYNAMIC interpretation. Only the first admits the chosen raw insertion. Reversing them must fail with “first input refuses insertion”. Each accepted result carries the proof distinguishing that constructor from the requested meaning. [Design implications and sources](../../../../../prior-art-and-library-reuse.md)

Use the insertion reproduction archive and follow its README to obtain a successful project build. Set BUNDLE to its extracted source directory, BUILD to its printed build directory, PROBES to the absolute directory containing this README, MATHLIB to the checked-out mathlib and LAKE to the pinned SDK's lake. Compile the comparisons outside the project build.

```bash
set -eu
out=$(mktemp -d)
cp "$PROBES"/{MathlibMappingProbe,MathlibMappingControls,PlacementObservation,RoundedCoverage}.lean "$out"
cd "$MATHLIB"
"$LAKE" build Mathlib.Data.Fintype.Fin Mathlib.Data.Finset.Card Mathlib.Order.Interval.Set.LinearOrder Mathlib.Logic.Function.Basic
export LEAN_PATH="$out:$BUILD/olean"
for mod in MathlibMappingProbe MathlibMappingControls PlacementObservation RoundedCoverage; do
  "$LAKE" env lean -DmaxHeartbeats=200000 -R "$out" -o "$out/$mod.olean" "$out/$mod.lean"
done
"$LAKE" env lean --run "$out/PlacementObservation.lean" "$BUNDLE/original-no-spare.elf" "$BUNDLE/occupied.elf" /example
```

RoundedCoverage derives a condition on the nominal lower and 64 KiB rounded upper endpoints equivalent to all four containment guards for the registered page sizes. The proof uses core Nat arithmetic. The actual observer additionally reports each page's rounded endpoints and checks PHT coherence.

HeaderAutomation is an independent Std-only comparison on a small branchy StateM program. Run Lean 4.37.0-rc1 directly on HeaderAutomation.lean. Removing the three vcgen_simp annotations or disabling vcgen simplification makes the same proof fail. With the annotations removed, adding the following line immediately after vcgen makes the theorem compile in both 4.36.0-rc2 and 4.37.0-rc1.

```lean
  all_goals simp [Header.withFlags, Header.withSize]
```

The ELF comparisons use Lean 4.36.0-rc2 (b35cb10c) and mathlib 25af27fb. These files are outside the selected CLI and source cost of the 185-module build.

To reproduce the separate ELFSage comparison, check out shigoel/ELFSage at 5820b10ff6594100f736c4009278188e14e96535 and use the paths from the insertion replay. The script builds the unmodified reader closure from source and checks the success and refusal for both files.

```bash
python3 "$PROBES/check-elfsage.py" "$(dirname "$LAKE")/lean" "$ELFSAGE" "$BUNDLE/original-no-spare.elf" "$BUILD/0-original-runpath-output.elf"
```
