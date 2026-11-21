# Fitting FORCE/SET with live cleanup and split zero fill

The original 67,328-byte GNU-linked AArch64 DSO now qualifies for the ordinary file command. Given its source bytes and literal `$ORIGIN/lib`, `PackageRpath.Ordinary.fromBytes` returns the requested RPATH effect, retained payload observations, wire validity and a proof of the reached `flagFile` action. Its byte array, the file written by that action, the corrected 86f63c64f native executable and upstream all have SHA-256 `72a9560488dca10184f6df3d61e412551aed10cc50cd35c8ecf4676eff2396ff`. The file write is subject to ordinary filesystem success. The earlier certificate’s refusal is preserved in the parent receipt. [Native and loader controls](../../README.md) · [Previous public domain](../README.md)

Three source observations establish this case.

1. Each independently elected original mapped role has zero `DT_VERNEED` rows. Its retained ordered nonpath rows establish zero requirements at the emitted role as well. The existing reader handles the empty case before dereferencing a version root. Sources with a root still take the original version traversal. [Version proof](absent-root.patch)
2. Cleanup is supported and bounded. `fittingCleanup` uses the original file and the fitted tag and slot assignments to project the future row and pool reads. `CleanupProof.Live.blocked` tests each byte of the enrolled obsolete and copied occurrences. A byte must change or be covered by a live spelling. The old and projected pools are elected independently. Existing frame and cleanup fixed-point theorems then establish that the *actual* normal cleanup returns the fitted bytes, including its ordinary fallback. Neither calling cleanup on the emitted file nor comparing its result is an admission test. The historical unsupported/unbounded shortcut remains available. [Fitted resource acquisition](FittedCleanup.lean)
3. The exported object spans two MiB of readable zero fill across LOAD boundaries. The source verifier now uses the ordinary reader’s `zeroFillCovers`, the same oversized-span test and its address-width bound. The licensed edits preserve file size and the elected ordered layers. Both object observations therefore reduce to the same symbolic zero value. Other spans retain their former source-window or virtual-byte proof. [Source frame and executable test](zero-frame.patch)

The independent theorem `Ordinary.fromOriginal` starts with source parsing, the elected fitting slot, original row and byte permissions, and the original ingress, retention, cleanup and wire resources. It derives actual fitting success, returned bytes, validation, payload and version readings, and the ordinary file action. `VerifyCommand` separately runs the real file action and compares the destination with those returned bytes. This theorem covers a single fitting path on its admitted ELF64 profile. The stronger source frame and bounded-cleanup predicates are sufficient conditions. A file that fails them may still admit another safe placement. The proof code repeats the original canonical selection in `Fitting.bound` and `fromBytes`; carrying the selection out of `bound` could save that source scan. This extension leaves normal product and runtime checks unchanged.

| Closure through both public roots | Modules | Physical Lean lines | Direct imports |
| --- | ---: | ---: | ---: |
| Prior fitting certificate on 86f63c64f | 260 | 44,190 | 556 |
| Absent-root and supported-cleanup proof, trimmed imports | 279 | 45,253 | 593 |
| Same proof using the symbolic object frame | 279 | 45,261 | 593 |

The measured command was the full `lean --run VerifyCommand.lean ORIGINAL '$ORIGIN/lib' DEST` on the split fixture, including elaborating the driver, running the source qualifier, publishing through `flagFile` and comparing its bytes. One local run per variant took 38.19 s and 1,287,108 KiB peak RSS with the bytewise virtual frame, then 1.43 s and 1,228,268 KiB with the symbolic frame. Both emitted the SHA above. An independent repeat of the optimized full command took 0.92 s after its separate kernel check. These are VM process costs for one witnessed file, including compiler memory. They establish no timing bound for other inputs or for a native editor.

The linked and spare-header originals also qualify. The file-backed-prefix control reaches the earlier object refusal and preserves a preexisting destination. The installed Nix Bash retains its previous positive certificate, ordinary write and exact 1,178,480 bytes for the different request `$ORIGIN/../lib`. [Exact inputs, outputs and refusal](controls.json.gz)

For an isolated replay, first run the parent's `rebind.py` as documented to produce `UPPER` from the authenticated normal product and SDK. From this directory run

```sh
python3 replay.py --sdk "$SDK" --product "$PRODUCT" --upper "$UPPER"
```

A flattened source-and-facet copy of that bound product can be supplied with `--lower`. The runner takes the exact changed/new sources by value, rebuilds their full research reverse, verifies each source, primary interface and actual direct import, kernel-checks both roots, and runs the four by-value DSO controls. Bash also runs when its hash-pinned store path is present. Its temporary files are removed on exit. [Source bundle](sources.json.gz) · [Final graph](bindings.json.gz)
