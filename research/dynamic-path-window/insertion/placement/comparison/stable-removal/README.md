# Stable standalone removal

An observed empty path list already has the requested meaning. `StableRemoval.remove` reads the common observation of the current input and returns that very buffer in this case. It requires no writable DYNAMIC slot, shift window, source watch, or insertion history. On a present path it calls the existing standalone remover. The returned proof uses the same observation at both ends. [Public operation and theorems](sources/StableRemoval.lean) · [Common meaning](../independent-removal/sources/CommonRemovedObservation.lean)

`useful` guarantees actual ordinary command success from either an empty-path observation or an independently admitted existing source plan. `empty` gives byte identity for the first case. `changed` keeps the exact previous target for a successful present-path operation. `again` proves actual reapplication to **every** successful result returns its whole buffer unchanged, irrespective of the policy initially used. The identity is for the pure ELF bytes. The CLI writes the requested output file; it promises no identity of filesystem metadata, loader caches, or external effects. [Theorems](sources/StableRemoval.lean) · [CLI](sources/StableRemovalMain.lean)

Four actual inputs from stored, fresh, and two no-spare requests produce exactly the earlier four removal outputs. Each newly emitted output then takes the identity branch and yields identical bytes. An unreadable file still leaves the destination sentinel intact. The four insertion/removal executions alone do not prove every setter-admitted input meets the remover’s resource predicate. [Hashes and results](controls.json) · [Earlier source conditions](../independent-removal/README.md)

Use the same RC2 SDK and Mathlib tree as the [parent](../independent-removal/README.md). After completing that build, copy its `imports` to a fresh `$BUILD/imports` directory. Compile the two ordered leaves with the existing strict helper. Its output includes the source, artifact, import and axiom records. [Build results and source counts](verification.json)

```sh
for m in StableRemoval StableRemovalMain; do
  python3 ../trailing-path-removal/compile-leaf.py "$BUILD" "$m" "$PACKAGE/sources/$m.lean" "$LAKE" "$MATHLIB" || exit 1
done
(cd "$MATHLIB" && LEAN_PATH="$BUILD/imports" "$LAKE" env lean --run \
 "$PACKAGE/sources/StableRemovalMain.lean" "$INPUT" "$OUTPUT")
python3 replay.py --inputs "$THREE_POLICY_CONTROL_OUTPUT" --imports "$BUILD/imports" \
 --lake "$LAKE" --mathlib "$MATHLIB" --out "$NEW_CHECK"
```
