# One certified NEEDED replacement caller

`certifiedReplacement` returns one byte array paired with one proof of the requested ordered two-view substitution, retained GNU version auxiliaries and the actual production command's reached publication. The ordinary and staged witnesses have the same dependent result type. An ordinary witness is tried first. On failure the same caller checks the dirty-cache stage. The acceptance equation proves that this combination accepts the union of the two checked families. A refusal reports the staged diagnostic. [Implementation and equation](NeededCacheChoice.lean) · [Result type](../needed-runtime-cache-role/NeededWitness.lean)

The ordinary theorem derives actual command success from original input, request and source resources. The staged theorem derives cache-removal success from original resources and qualifies the actual intermediate file for substitution. The acceptance equation does not derive arbitrary dirty-cache intermediate eligibility from the original file. A fallback can repeat source reads. The two-stage checker is research code. The production command continues to select the actual operation by its own request and source metadata. [Ordinary proof](../needed-runtime-cache-role/README.md) · [Staged proof](../needed-runtime-cache-stages/README.md)

One runner produces all four exact native outputs for canonical and hidden cache notes with versioned and unversioned dependencies. The paired source controls show that each branch contributes two positives and declines the other two. The versioned case forces the existing cache removal and re-election of string-table indices on the actual intermediate. The unversioned case keeps its active cache. [Actual command comparison](branches.json) · [Ordinary controls](../needed-runtime-cache-role/roles-3836.json) · [Staged controls](../needed-runtime-cache-stages/native.json)

The shared leaf adds 20 physical lines to the previously matched 24-module proof union. The standalone runner adds 13. The final 103-module repository-owned source cone contains 27,660 physical lines, including 1,857 in 25 research modules. The joint audit imported the new leaf with the 24 source-matched ancestors and checked all 848 declarations for standard axioms. The second proof entry point remains available for direct stage diagnosis. A first trial defining another global `main` collided with the imported production entry point. The checked-in runner uses the established proof-input environment protocol instead. [Ancestry and audit](verification.json) · [Source cost](source-cost.json)

## Replay

Use the same native production worktree at 3836c52 and Lean 4.29.1 setup as the adjacent ordinary package. Build the production executable and its proof-only ByteRoundtrip target. Run the verifier with this 25-source catalogue. Generate the four native case directories by following the ordinary package's cache-role replay; set CASES to the directory containing its roles.json.

~~~sh
old="$PACKAGE/../production-needed-public"
python3 "$old/verify.py" --lean "$LEAN" --repository "$REPO" --production "$PRODUCTION" \
  --revision 3836c52 --catalogue "$PACKAGE/source-pins.json" --output "$FRESH_BUILD"
python3 "$PACKAGE/replay.py" --lean "$LEAN" --imports "$FRESH_BUILD/imports" \
  --production "$PRODUCTION" --cases "$CASES" --out "$FRESH_RESULTS"
~~~
