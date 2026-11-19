# Comparing program-header observations without copying the RX window

The public context observes the PHT link address and whether its bytes agree with the selected RX mapping. A 4, 16 or 64 KiB page determines which file window supplies the mapped bytes. The previous computation materializes every byte of that window and discards the array after comparing the PHT. On the original fixture there are seven ELF64 program headers. Each comparison consumes 392 bytes.

A window needs only its virtual start, length and file offset to answer this query. The fused observer obtains the same window, verifies the same bounds, and compares the two file origins directly. The origins may differ. All original failure paths, including rejection when the whole RX window falls outside the file, remain observable. This experiment uses the full RX value when the caller requests it and specializes the caller that discards it. [Extensional equality of the page query](ProjectedObservation.lean) · [Change to the actual context body and proof of equality on every input](context-comparison.patch).

## Reproduction

Start with the insertion reproduction archive and the build directory printed by its compiler. Use absolute paths for the environment variables below. Run these commands from the pinned mathlib checkout with the pinned SDK’s lake executable. Set `BUNDLE` to the extracted archive directory, `BUILD` to its successful build, `TRIAL` to this directory and `LAKE` to the executable.

```sh
set -eu
work=$(mktemp -d)
export LEAN_PATH="$work:$BUILD/olean"
cp "$TRIAL/ProjectedObservation.lean" "$work/"
patch --silent -o "$work/FusedInsertionContext.lean" "$BUNDLE/sources/InsertionContext.lean" < "$TRIAL/context-comparison.patch"
for module in ProjectedObservation FusedInsertionContext; do
  "$LAKE" env lean -DmaxHeartbeats=200000 -R "$work" -o "$work/$module.olean" "$work/$module.lean"
done
for mode in old fused fused old old fused; do
  "$LAKE" env lean -DmaxHeartbeats=200000 --run "$TRIAL/RunObservation.lean" "$BUNDLE/original-no-spare.elf" "$mode" 20
done
```

The equality theorem covers every file, parsed boundary and elected watch accepted as arguments, including failures in the observer. Timings concern the interpreted context query on one input. They exclude parsing the input boundary. The comparison compiles an 88-line window and fusion module, a 69-line generated context including its proof, and a 19-line benchmark. The full public CLI and the 185-module release use the existing observation. [Benchmark harness](RunObservation.lean).

Across three trials per implementation, the median time for 20 complete observations was 1.179 s before fusion and 0.478 s after it. The independent pair measured 1.180 s and 0.479 s, respectively. All eight runs returned the same digest. The universal semantic claim comes from the caller equality theorem. [Input, timings and source digests](verification.json).
