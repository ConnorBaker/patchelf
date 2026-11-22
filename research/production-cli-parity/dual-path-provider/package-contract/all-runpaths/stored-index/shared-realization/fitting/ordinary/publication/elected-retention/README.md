# Reusing the exact object rosters on ordinary FORCE

On selected `5590f961f`, two placement checks share the same three-step tail. `MappedPathSet.checkElected` (MappedPathSet.lean:261–263) and the multiple-occurrence arm of `PathOccurrences.check` (PathOccurrences.lean:101–103) compare dynamic policies, call `retainChanged`, and check versions in that order. On a changed file `retainChanged` does relocation retention first and then calls `initialObjects` on each file. Each call runs the entire `pathNameSource` acquisition even when its elected result is already in hand. An identity skips those two acquisitions. Bare FORCE publication also consumes the same cache-aware object relation, directly using the two rosters it has just acquired (Flags.lean:413–417). Its version, requested-name and OS-payload checks have different order and error messages.

`Chall.same` specializes the original function to those two actual roster acquisitions. The equation covers every successful and failed result, including identity, relocation or object errors and cache-note erasure. Its only premises say the two supplied rosters were in fact elected by `pathNameSource` on the corresponding bytes. It provides no construction or acceptance premise for a requested edit. On the normal registered path, source/target election is already performed by the chooser or its caller. [Strict-compiled comparison](Challenge.lean)

We deliberately supplied a modified source view, increasing each declared static symbol table length by one and leaving names, role order, dynamic policy and the complete original and emitted files unchanged. On both saved normal outputs for the small GNU DSO and the tight Conda libzstd, the actual public `checkElected` still succeeds. Substituting the supplied view into object acquisition instead yields `invalid symbol table in dependency spelling`. Both computations agree when given both real rosters. This falsifies all-input replacement in the public supplied-context helper. It does not exhibit a bad elected original.

The earlier FORCE fitting route can return from `storedMode?` (Flags.lean:801–815, 869–878). For single non-counted operands the existing projection already proves the occurrence check on the *same* bytes. The installed Bash OS-payload low-byte example passes that fit and occurrence check, but actual publication refuses. The growing FORCE fallback (Flags.lean:1472–1482) tries the historical and then the source-compatible move, each *including* cleanup and checks. On the moved-VERSYM originals the former refuses and the latter succeeds. Hoisting the checks after the first byte-producing writer loses the retry. On failure of both the caller reports the earlier ordinary error. Also, cache publication, header lowering and startup-table retention can change a proposed buffer before final inspection (Flags.lean:373–375, 612–632, 749–756). The final independent check has to follow those changes. For the selected AArch64 growing fallback specifically, StackPlacement.lean:373 makes startup-table retention return the candidate unchanged; that identity should be used on its actual machine profile. [Fitting counterexample](../../public-review/README.md) · [Existing single-operand projection](../PublicationProjection.lean)

**Costs.** The normal Main census is 146 modules, 34,309 physical lines and 343 direct imports. Extracting the old three expressions to one four-line function with one separating blank line and changing both sites from three lines to one adds one production line and eliminates zero acquisitions. Folding the old four-line `retainChanged` body into a six-line common tail saves two production lines but removes an exported function used by active research. A replacement research wrapper of four lines plus a separator already cancels those savings. Existing proofs directly unfold both `checkElected` and `retainChanged`, including PublicationProjection.projections and ExactObjects.retainedAt. Either source change in MappedPathSet reaches 18 actual source-reverse Main modules. No new direct module import is needed. These are measured-text projections; the candidate was exercised as an additive leaf, with zero production source removed.

The useful narrow experiment would carry the two subject-specific elections into the checker on the fresh ordinary route and use the equality here. Keep the generic supplied-context computation and its error order for existing callers. For the single-route fallback this requires an election witness at Flags.lean:1132 and the target election inside `MappedPathSet.check` at line 269; the earlier target at Flags.lean:1135 predates cleanup. A defaulted certificate or private checked continuation has an adapter/proof cost in addition to these two call sites. Reuse the existing publication projection and compare the *same original and final* after cache/headers. This could save two full elections for every reached changed check. The benchmark excludes acquisition of the supplied rosters in both arms. In one interleaved VM trial, tight libzstd took 1089–1174 ms with re-election and 203–207 ms reusing it. The small DSO took 7–8 and 3–6 ms. These are retention timings, not timings of a rebuilt CLI. [Timed leaf](Bench.lean) · [Measurements](bench.log)

**Replay.** Use the published matching native-70ce8a2c5 Lean 4.29.1 compiler prefix (the selected integration has identical product sources). Generate the two original/CLI pairs in a scratch directory as follows. Set PLAIN to the archived `ordinary/coverage/pool-source/index/selected/moved-versions/after-clean/one-import/plain.so.gz`, INSTALLED to the pinned Conda libzstd and EDITOR to its d90c3369 native editor. The four SHA-256s are in [the input hashes](inputs.sha256).

```sh
python3 - "$PLAIN" "$INSTALLED" <<'PY'
import gzip, struct, sys
from pathlib import Path
a = bytearray(gzip.decompress(Path(sys.argv[1]).read_bytes()))
assert a[3952] == 24
a[3952] = 228
Path("moved4096.so").write_bytes(a)
b = bytearray(Path(sys.argv[2]).read_bytes())
struct.pack_into("<QQ", b, 0xff480, 0x6ffffff0, 0xf0068)
b[999555] = 0xa5
Path("tight-original").write_bytes(b)
PY
for f in moved4096.so tight-original; do
  "$EDITOR" --force-rpath --set-rpath '$ORIGIN/../lib' --output "$f.cli" "$f"
done
```

Copy Challenge.lean, Bench.lean and inputs.sha256 to that directory. Set `PATH` to include that SDK's bin directory and `LEAN_PATH` to the absolute current trial directory followed by the product prefix. Run:

```sh
sha256sum -c inputs.sha256
lean -DwarningAsError=true -o Challenge.olean Challenge.lean
leanchecker Challenge
lean --run Challenge.lean moved4096.so moved4096.so.cli
lean --run Challenge.lean tight-original tight-original.cli
lean -DwarningAsError=true Bench.lean
```

Each row is `ok [ok (), ok (), ok (), error "invalid symbol table in dependency spelling", ok ()]`. The kernel audit reported propext, Classical.choice and Quot.sound. The 40 project ancestors were copied by value and checked against the native ledger. No product branch, full CLI build or native executable was produced.
