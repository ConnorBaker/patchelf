# RUNPATH queries during mixed actions

Source `57a5f7ba` replaces four legacy print decoders with the same `PrintPath.read` used by the standalone command. Source `8b3bbb7c` additionally admits printing into the existing foreign path route. Both descend from `4a467e7f`.

A query consumes the bytes reached after earlier OSABI, SONAME and interpreter changes, before the path mutation. It writes counted bytes plus a newline. A debug-only NOBITS source still produces no line. Printing remains visible when a later action fails. Final parsing, validation and publication remain in their existing positions; the foreign route retains the original file for publication/cache comparison.

The retained `pool-runtime-only` input demonstrates the bug: plain printing reads `B`, while the old mixed OSABI command printed `A` even though only header byte 7 changed and the edited file still reads `B`. The corrected mixed command prints `B`. The 33-case grid covers the eleven retained printer inputs, raw `FF`, opposite table rows, section-only inputs, later path refusals, and debug data. `foreign.json` adds six ARM ELF32LE and s390x ELF64BE checks with raw `FF`. Their path edits print first and then encounter the existing allocating version-writer refusal; this does not establish successful foreign allocation.

`MixedPrint.lean` proves the actual `classActions` IO expression for the mixed OSABI command from a source view, the independent ABI parser result, the source header write guard, and the query on the explicitly computed source OSABI stage. Its conclusion emits the selected raw line and then performs the existing final class-view check. It does not assume future writer/validation success or claim successful publication. Two additional laws cover the generic raw line and no-line cases. All three compile with the standard axioms at the default heartbeat budget.

`stage.py` makes a synthetic discriminator by selecting byte 7 as the runtime path pool. Plain printing emits an empty line; mixed OSABI printing emits byte `03` and newline. This distinguishes a reached-stage query from capturing the original input. It is not evidence of native-loader validity.

The actual Flags source changes by zero physical lines and minus one nonblank line across both patches. The research proof is 61 physical lines; it is separate from production. Flags and Main were rebuilt against a coherent copy of the established parent. No new native executable was linked here; the combined build owner supplies that independent endpoint.

The canonical retained printer generators are in [the projected printer package](../runpath-runtime-refinement/aarch64-stored-production/current-removal/composition/original-source/decoy-repeat-set/print-rpath/projected/README.md). `receipt.json` pins each of the eleven inputs. Replay accepts either a separately built executable or the actual interpreted `runFlags`:

```sh
python3 replay.py --fixture-root FIXTURES --exe PATCHELF --output EMPTY_DIRECTORY
python3 replay.py --fixture-root FIXTURES --lean LEAN --lean-root LEAN_PROJECT --output EMPTY_DIRECTORY
```

The foreign replay takes `--foreign-root` containing `arm-prepared.so` and `s390x-prepared.so`, `--reference` for the pinned C++ producer, `--lean`, `--lean-root`, and an empty `--output` directory. It uses C++ only to establish the raw-byte source spelling, then executes the actual Lean command.

The interpreter replay was exercised from a path containing spaces. `controls.json` preserves the prior command statuses and diagnostics alongside the corrected observations. Initial broad proof simplification timed out; the final proof prevents accidental unfolding of the actual ELF readers. The first foreign test wrongly required a successful allocating edit; its genuine refusal is retained in the final report and described above.
