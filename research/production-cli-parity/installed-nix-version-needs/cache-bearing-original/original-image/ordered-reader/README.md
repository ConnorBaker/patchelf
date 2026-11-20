# Ordered path-name acquisition on the f8 reader

The production reader now names its linked-section, mapped-origin and world steps. Both the original byte interpreter and the cache/path source proof use Lean's existing `forIn` traversal. The identified file format is an explicit input to each step. No alignment, origin, cache or target-success premise was added to the file reader. For **every** byte array the new `pathNameSource` returns exactly the old `Except` result. This includes identical error text and order on malformed input, original discovery returning `none`, and every field of a successful role acquisition. The proof unfolds the two readers and uses congruence after making the lower interpretations opaque. The comparison source retains the original function solely for this regression theorem. [All-input theorem](source/ReaderComparison.lean)

The actual source qualifier uses one existing producer, `acquireRole`, to compute a runtime role and certify its output-file read from original resources. A small monadic equation relates that interpreter to a single iteration of the production reader, for successes and errors alike. It splits on the elected extent and uses bind associativity. This retires a second copy of the qualification, including the duplicated stride-case proof. The section qualifier now certifies the same production section step. The final successful aggregation uses the same registered world and section results. [Runtime step](source/WorldAcquisition.lean) · [Linked section](source/LinkedAcquisition.lean) · [Final read](source/ReadSource.lean)

| Maintained source cone | Original | Share only the existing research producer | Share producer and production steps |
| --- | ---: | ---: | ---: |
| SourcePlanImage, physical / nonblank | 32,172 / 28,925 | 32,139 / 28,891 | 32,110 / 28,858 |
| ImageCLI, physical / nonblank | 35,390 / 31,864 | 35,357 / 31,830 | 35,328 / 31,797 |

The combined change costs the ordinary product reader 13 physical lines (118→131) and adds 3 unfold lines to an existing ordered-roles proof. It saves 12 lines in linked acquisition, 60 in world acquisition and 6 in the final read. Relative to the proof-only alternative, the extra gain is 29 physical lines in the complete original-image caller. The compiled reader's Lean IR changed from 237,312 to 228,128 bytes. This measures a module artifact, without a speed or native-binary-size claim. The product change is `0b629261` on `f8fa9433`. The proof-only variant applies to the unmodified product. [Alternative](proof-only/WorldAcquisition.lean) · [Calculated whole cones](cost.json)

The source qualifier must return evidence about a target interpretation while acquiring its resources solely from the original file. The small dependent `sourceLoop` still performs that operation. Attaching a proof of success to a target-file read would change applicability. The actual production `forIn` suffices for sharing the step's denotation, so this trial adds no Mathlib, WP or new traversal abstraction. It preserves the current list append and the same ordered observations.

The strict successor build rebuilt all 54 source-reverse dependents within the 167-module ImageCLI cone, including the 41 affected modules of the 145-module SourcePlanImage cone. The others use the established parent compiler bindings. Historical experiments and the normal native application outside these roots were not rebuilt. Two installed cache-bearing inputs exercised the source-only qualifier against the complete ordinary f8 native output bytes. One role and five worlds were recovered on each. The CLI is the certified image comparison driver. The checked statement concerns the actual byte reader and this existing construction, not an unconditional specification of package resolution or the OS loader.

## Replay

Use the pinned 4.29.1 AArch64 SDK. Supply a source tree containing the reader commit and the f8 build's unchanged production dependencies. The default builds all research sources and the complete reachable production source reverse using Lean; it does not link a native binary. The optional `--verified` directory reuses already verified successor artifacts and still recompiles the driver, runs the independent kernel check, and checks every source and imported facet against the complete [catalogue](catalogue.json.gz).

```sh
python3 replay.py --sdk "$SDK" --product "$REPO/lean" --out "$FRESH_DIR" \
  --case "$CLI_SOURCE" "$CLI_REQUEST_FILE" "$CLI_EXPECTED_OUTPUT" \
  --case "$LIB_SOURCE" "$LIB_REQUEST_FILE" "$LIB_EXPECTED_OUTPUT"
```

Obtain each expected file by running the frozen f8 binary with `--force-rpath --set-rpath @REQUEST_FILE --output EXPECTED_OUTPUT ORIGINAL`. Controls use immutable source, request and output hashes. The installed-source profile requires the original resource guards. The full old `Except` equality needs none of them.

Early trials recorded a timeout when `rfl` unfolded the low-level readers and failures in a proof that still expected anonymous loop bodies. The accepted comparison keeps those readers opaque and opens the three named steps explicitly in the original paired reader proof. The version file required by `Patchelf.CLI.Flags` is installed before compiling its source reverse.
