# Independent ordinary fitting replay

Exact parent `fa9dd395`, production `9e5495de`. Both installed originals pass the actual `Fitting.ordinaryPlace` source certifier and its ordinary `Evidence.place` / `PathOccurrences.check` computation. The outputs equal the certified values and the separately generated normal native outputs. This is finite interpreted execution using the owner's clean, rebuilt 79-module research cut, **not an independent cold build**, a new executable build, or a proof of operating-system publication.

| Original | Request bytes | Seconds | Native target SHA256 prefix | Result |
|---|---:|---:|---|---|
| installed `nix`, `099b6b11` | 703 | 201.90 | `09556983` | all checks true |
| installed `libnixstore`, `e27c0516` | 537 | 219.38 | `65c1a17c` | all checks true |

Each reports successful source certification, changed output, requested meaning, unchanged version reads, and unchanged import reads across five worlds. Each world has two views with 12,007 or 4,957 import entries respectively. Exact inputs, requests, targets, logs and artifact pins are in `summary.json` and hash-bound `evidence.json.gz`.

All 79 clean research source hashes independently match the binding catalogue and exact Git blobs. Their actual clean `.olean` digests are recorded. Ancestor compilation and standard-axiom checking are the owner's clean replay, not duplicated here. The ten new source files directly compared with `fa9dd395` all match, including `NormalFit.lean`.

## Discriminating refusals

* Marked CLI `ff9cde2f`: one changed byte at file offset 852, same length and same 703-byte request. Actual `ordinaryPlace` rejects `outside source encoder frame`. The diagnostic evaluates the existing source predicates: typed source accepted; content, pool bytes, file bound and separation true; only `encodeBody e = src` false. This is a normalization restriction of this proof route, not demonstrated invalid ELF or an object conflict.
* Live-object library `fc81d86b`: actual parser/typed-file certifier succeed, but `exclusivePath?` finds no fitting slot. `ordinaryPlace` rejects `outside typed fitting subset` before the physical-wire and object/version enrollment stages. The source object at the changed byte is 47; the already generated actual 9e fallback target `d5556587` also reads 47 through the real dynamic loader and `dlsym`. This refusal does not imply ordinary-command refusal. The uncontrolled naive overwrite in the original shared fixture reads 36; that historical result is not recounted as a new run here.

These two refusals do not exercise a later registration failure. `marked` in the Lean certifier means capturing a successful original reading, not Nix store registration.

## Package reference check

Actual Nix `RefScanSink` reports the designated old dependency hash on each original and not on either matching native target; independent raw counts are 1→0. The separate GCC hash remains reported on all four files. This is candidate-set membership, not store registration, complete dependency enumeration or a universal cleanup theorem. No store is written. An initial invocation with bare hashes failed (`BadStorePath`); the corrected invocation supplies full `hash-name` basenames. Both attempts remain in the archive.

## Portable replay

Supply the matching SDK and source-pinned, dependency-consistent imports; neither a mutable production build directory nor these historical absolute paths are required by the runner:

```sh
python3 replay.py --lean "$LEAN" --imports "$IMPORTS" \
  --driver ../source/NormalFit.lean \
  --case cli "$NIX_ORIGINAL" "$CLI_REQUEST_FILE" "$CLI_NORMAL_TARGET" \
  --case lib "$LIB_ORIGINAL" "$LIB_REQUEST_FILE" "$LIB_NORMAL_TARGET" \
  --report fresh.json
```

The runner verifies the exact driver digest, pins every input before execution, and verifies unchanged input hashes afterward. Add marked/conflict cases with the same four operands. A fresh invocation reproduced both exact refusal messages. The output argument to `NormalFit` is a read-only native comparison file; the runner creates only its report.

`SourceWire.lean` is an additional diagnostic, not part of production or the source theorem. Run it using the same SDK/imports with `--run SourceWire.lean INPUT REQUEST_FILE`. No target input or target reader appears in that diagnostic. Earlier diagnostic compile errors (missing namespace and Prop formatting) remain archived; the final source runs strictly. No production source or applicability predicate changes in this packet.
