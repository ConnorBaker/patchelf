# Whole-image equality: independent functional review

The selected source is `52c4f013dc5ff80d77287ccfc5409cdead8be240`, directly
on `ce64dc3b741ade614bc5037676c8dd1ff705bb61`. The only source change adds
an extensionally equal `BEq ByteArray` implementation and a `@[csimp]` theorem
in `lean/Patchelf/Elf/FileTrailer.lean`. Actual CLI callers and all tests remain
unchanged. The earlier explicit-call-site candidate `a521758` was retained as
comparison evidence; no full functional suite was run on that unselected cut.

The reviewer read Lean 4.29.1's `Std.Data.ByteSlice` definition and the runtime
implementation at SDK commit `f72c35b3f637c8c6571d353742168ab66cc22c00`.
A whole-array slice begins at zero and ends at the array length; native comparison
checks both lengths and then compares those bytes. The elected theorem equates
the entire BEq instance, rather than only proving agreement on supplied examples.
An independent pinned-SDK import and theorem application compiled with only
`propext`, `Classical.choice` and `Quot.sound`. The actual generated Flags C has
12 calls to `lean_byteslice_beq`. This inspection concerns the actual compiled
callers; it does not infer performance from the theorem alone.

The owner rebuilt from a never-trial copy of the established consistent ce64
parent, forcibly removing all generated artifacts for the nine source-reverse
modules and executable. The reviewer independently checked every one of the
176 source-archive members against Git, the complete fresh-module list and
successful warning-free build log, and the frozen executable digest. This is
independent inspection of the owner's affected rebuild, not an independently
fresh build of the whole project. An earlier trial directory was not used as
the authoritative source-consistency argument.

The functional replay began only after the timing owner released the prepared
upstream fixture directory. It reused ce64's exact fixture directory, native
reference, tool digests, script order, seed `20261119`, 25 requested property
iterations, native hello, packed-PHT coreutils input and qemu runner. The
repository and official suites own separate scratch directories. This review
makes no timing claim.

The official suite passed **64**, failed **zero** and skipped **nine** scripts.
The repository suite passed **74**, failed **zero** and skipped **one**. Every
script name, source digest and disposition agrees with ce64; the official
results also agree with the native reference. The seeded property test passed
25 generated cases and skipped six in 31 attempts, with zero failures. The nine
whole-script skips are five x86_64-host requirements, two absent MIPS dynamic
entries, one ELF32 requirement and one unexercised linker relocation. The local
skip is that same conditional version-definition relocation. None is a new
regression or a missing test invocation.

See `receipt.json` for generated counts, exact executable/source/build bindings,
per-case comparisons and skipped cases. The native reference is official upstream
`2b4b49d36b62690860414dd127f567be4f1f3208`; all original fixture hashes were
checked before and after execution. Passing this finite corpus establishes no
new general ELF validity, loader or useful-source construction theorem.

## Replay

Use the existing [preparation script](../prepare.sh), [official runner](../run-parity.py)
and its `combined` suite,
using selected commit `52c4f013dc5ff80d77287ccfc5409cdead8be240` and its
built executable. Use Lean 4.29.1 and the declared dependency revision. The
selected and ce64 test scripts are byte-identical. The same fixture path matters:
some scripts derive literal requested RPATH bytes from their working directory.
A different path is a distinct request and should be recorded as such.

The record retains the original session's fixture path for exact comparison;
`/tmp` log locations are session evidence, not promised portable build inputs.
The checked-in preparation and runners are the portable replay route.

With `SRC` the selected checkout, `REPO` its Git repository, `UP` the pinned
upstream source, `BUILD` its prepared private fixture build, `BIN` the selected
Lean executable, `REF` the pinned C executable, and `OUT` a new directory:

```sh
python3 "$SRC/research/production-cli-parity/run-parity.py" \
  --repo "$REPO" --src "$UP" --build "$BUILD" --exe "$BIN" \
  --output "$OUT" --tool-path "$TOOL_PATH" --suite combined
PATCHELF_BIN="$BIN" PATCHELF_C_BIN="$REF" PATCHELF_REFERENCE="$REF" \
  PATCHELF_UPSTREAM_2B4B49D="$REF" PATCHELF_TEST_HELLO="$HELLO" \
  PATCHELF_TEST_LS="$COREUTILS_LS" PATCHELF_TEST_LS_RUNNER="$QEMU_X86_64" \
  LC_ALL=C sh "$SRC/lean/tests/run.sh"
```

Supply the same hash-matched tools, hello, x86-64 coreutils and qemu inputs
identified in the receipt to reproduce this configuration. The official runner
sets the recorded property seed and iteration count and verifies the original
top-level fixture bytes survive. Do not share its mutable build directory with
another run.
