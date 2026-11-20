# From a literal fitting path command to its destination write

On production `9e5495de`, `qualifiedRun` checks the original bytes and literal argument strings once. Success returns the actual parsed ELF, its accepted path slot, and an IO equation for `runFlags ["--set-rpath", text, "--output", dest, file] true`. The intended result is the original bytes with the selected physical slot write. The qualifier supplies both debug cases from one source check. The actual environment read, debug configuration, processing trace, input read, output write, possible chmod and warning, exception reporting and exit code remain in the equation. A failed read follows the native error path. Reading different contents takes the original handler continuation on those bytes. [Source qualifier](FittingQualifiedRun.lean) · [Literal process argument proof](FittingLiteral.lean) · [Single-file IO equation](../FittingRunFlags.lean)

The installed Nix CLI and libnixstore both passed. For each, the returned one-word emission matched the complete independent normal output. A separate invocation of the pinned normal executable used its actual literal request and a relative destination containing spaces. It exited zero, wrote the same bytes, and left the original store file unchanged. Input, request, executable and output hashes are recorded. [Observed results](expected.json) · [Checked output comparator](InspectQualified.lean)

The sources use the IO publication modules from `f81ae53d`, the real process parser from `b6093223`, and the joined `FittingPublic` and `FittingUniform` source proofs. The two new proof leaves passed strict Lean 4.29.1 compilation and independent kernel replay. The separate proof census records their complete import bindings. Use the compiled research directory and exact product checkout for the executable replay.

```sh
python3 replay.py --sdk "$SDK" --exe "$FROZEN_9E" --product "$PRODUCT_LEAN" \
  --proof-dir "$JOINED_PROOF" --out "$NEW_DIRECTORY"
```
