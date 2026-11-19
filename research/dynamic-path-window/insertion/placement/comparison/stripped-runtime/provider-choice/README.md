# Generated stripped provider-resolution discriminator

This is a separate generated control, not an installed ecological sample. A benign stripped AArch64 app calls `choice()` and prints its result. Two private `libchoice.so` implementations return 11 and 22. They have the same SONAME. The app is initially linked without a path, then frozen production `ce64dc3` adds **trailing DT_RPATH `$ORIGIN/first`** using `--force-rpath --set-rpath`.

With exactly the same explicit environment, `LD_LIBRARY_PATH=/tmp/patchelf-stripped-choice/second`:

| Bytes executed | Native stdout | Exit |
| --- | --- | --- |
| Initial pathless app | `choice=22` | 0 |
| App with RPATH to first | `choice=11` | 0 |
| Actual Lean trailing-removal output | `choice=22` | 0 |

The source has no full static SYMTAB. It has dynamic GNU hash/version evidence, NEEDED `libchoice.so` and `libc.so.6`, and the only live path is the final live DYNAMIC row (index 27), followed by DT_NULL. PT_DYNAMIC is at file 64904/VA 130440 with 512-byte extent. Source SHA is `1a9f0336d7406660fd2eb5709cfaf80e893dff058ced8b074a60c5620b8f1a9b`; Lean output SHA is `1ba398e0f24005dd6e2d4a41af9faf46efad162aa6ee42ce2eefeb02fed9a868`.

The public `ElfDenotation.StrippedRemoval.remove` was actually run, not replaced by a Python/C deletion. It first calls actual `DirectBoundary.readBoundary`, then `admit before` returning a dependent `Admission` with `Resources`, then the actual `TrailingPathRemoval.construct`. The CLI exited 0 and emitted the output, so this specific new source **passes actual reader and source admission**. There was no hash/version-reader refusal on this fixture. The executed source API hash and command are preserved in [result.json](result.json) and [lean-removal.json](lean-removal.json). Kernel/proof-closure publication is the removal owner's separate responsibility; this package does not claim a fresh independent Lean build.

Before native execution, the independent verifier required the emitted bytes to equal this known benign source everywhere except the eight-byte final RPATH tag, set to zero. Its residual VALUE and old path bytes remain. [native-after.json](native-after.json) pins all three native outputs; stderr is empty and source/provider hashes are checked. This tests a real change in chosen provider, not just unchanged program success or a printed path. It does not establish arbitrary program/loader equivalence or a wider source domain.

## Reproduce

1. Run `make-fixture.py --out NEW_DIR --tool PINNED_CE64DC3_TOOL` on AArch64. This compiles and strips the small app/providers from the embedded C source; it performs no native app execution. Exact compiler/tool command provenance from the observed run is in [generation.json](generation.json). Different compiler/linker versions may yield different input bytes.
2. Build the separately published `StrippedRemovalMain` and its exact source closure. With the pinned SDK/mathlib and coherent imports, run:

```sh
LEAN_PATH="$REMOVAL_IMPORTS" "$PINNED_LAKE" env lean -DmaxHeartbeats=200000 \
  --run "$REMOVAL_SOURCE/StrippedRemovalMain.lean" "$NEW_DIR/with-rpath" "$NEW_DIR/lean-after"
chmod 700 "$NEW_DIR/lean-after"
```

3. `python3 check-native.py --fixture NEW_DIR --after NEW_DIR/lean-after --report NEW_REPORT.json` verifies the exact allowed byte edit and executes only the intentionally benign fixture apps. Use an AArch64 host with the ordinary compatible libc/loader. `NEW_REPORT.json` must not exist. The tool uses an explicit environment with only PATH, locale and the private provider directory. It checks the generated app/provider hashes, exit/stdout/stderr and unchanged bytes; no host original is edited.

The Lean executor is a declared external source dependency, not an embedded temporary-path binary. Historical private paths in JSON identify the actual run; scripts accept new private paths. No fabricated source-admission result, manual fallback deletion or claim of standalone general removal usefulness is included.
