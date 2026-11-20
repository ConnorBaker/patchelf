# Ordinary fitting SET through final ELF validation

On the installed AArch64 Nix executable and libnixstore, the ordinary 9e SET operation returns the original file with one physical path-slot assignment. The source qualifier covers the changed, nonempty request, the real flag action sequence, trailer restoration, optional cleanup and final output validation. The output bytes are exactly `emit src a.words` from the elected original slot. The result stops at `ordinaryPathOutput`. Later preferred-candidate checking, repair and filesystem publication occur in the calling `flagFile` branch. [Source-qualified endpoint](FittingOrdinary.lean)

| Original | Slot bounds within its pool, inclusive | Original trailer holes | Holes containing data | Physical assignments |
| --- | ---: | ---: | ---: | ---: |
| Nix executable | 195403–196160 | 3 | 0 | 1 |
| libnixstore | 404880–405468 | 1 | 0 | 1 |

For each run the original roles exceed the bounded-cleanup limit. The optional cleanup therefore leaves the proposed bytes unchanged even if its target role read fails. The original split retains the complete body. Its holes contain no nonzero data, which makes trailer restoration return the candidate on both the identity and changed branches. The qualifier runs `validateElfFile` on the typed ELF constructed from the original file and request. The emitted-byte parser theorem identifies that same ELF as the result of reparsing the physical assignment. Together those facts discharge final `validateBytes` for the actual returned bytes. [Trailer and validation proof](FittingOuter.lean) · [Two source runs](cases.json)

## Replay

Supply the frozen `9e5495de` production build and its matching Lean 4.29.1 SDK. The source authorities for the research imports are `ad0b842e` (ordinary cleanup), `244d182d` (single action) and `02871ef6` (fitting flag state). The research import directories must contain the checked `CleanupSource`, `FittingActionSource` and `FittingState` modules plus their dependencies. The driver checks the direct import hashes, compiles each of the three local modules with warnings as errors and a 200,000-heartbeat limit, and runs `leanchecker` on each. The optional case arguments rerun the full qualifier on original bytes with the corresponding request file.

```sh
python3 replay.py --sdk "$SDK" --product "$PRODUCT_LEAN" --out "$NEW_RESULTS" \
  --imports "$CLEANUP" "$ACTIONS" "$STATE" "$OTHER_RESEARCH" \
  --case "$NIX" "$NIX_REQUEST" --case "$LIBNIXSTORE" "$LIB_REQUEST"
```

The local endpoint and control comprise 121 physical Lean lines. The imported proof and product cones have separate costs. [Compiler and kernel receipt](receipt.json) · [Direct artifact hashes](imports.json) · [Control](OrdinaryCases.lean)
