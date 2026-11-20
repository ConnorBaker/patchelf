# Production NEEDED integration comparisons

The baseline is the production executable at 87ac76c and upstream 2b4b49d. Both update ordinary DT_NEEDED and version-provider references in the shared-pool fixture. Their outputs execute in the provider world with exchanged names. On two split-pool sources, their replacements update the linked version filename but leave its runtime filename out of bounds. Each source reproduces under replacement alone, with a simultaneous OS ABI change and with a genuine new search path. The two extra requested fields are present in the emitted bytes. The tests re-read the outputs through an independent ELF inspector. They execute a guest only after the two provider interpretations agree with the expected transformation and the ordered auxiliaries survive. [Comparison](paired-readers.py), [fixture generator and inspector](../after-runpath-frontier/needed-substitution/replay.py), [complete baseline records](baseline.json.gz).

On the four additional x86-64 guest scripts, 87ac76c passes header-load-pht-growth and executable-header-rewrite. The page-growth test expects the first LOAD address to decrease by 4,096; the emitted first address remains 4,194,304. The strip test expects distinct address-minus-file-offset values for its first two LOADs; both are 4,194,304. The actual page-growth output and all six continued strip stages execute successfully with the expected return value 46 and the same stdout. Upstream passes all four scripts. Its first LOAD decreases by 4,096 and its post-strip address-minus-offset values are 4,186,112 and 4,190,208. These finite controls distinguish a genuine script failure from failure of its eventual application observation. [Guest harness](../replay-x86-layout.py), [continued page-growth observation](guest-tail.py), [pinned upstream scripts](https://github.com/NixOS/patchelf/tree/2b4b49d36b62690860414dd127f567be4f1f3208/tests).

The 73 official host verdicts and 79 local cases already have source-bound baseline receipts. A separate upstream invalid-ELF script returned 1 on the Lean baseline and 0 on C. Guest verdicts are counted separately throughout. [Baseline official verdicts](../raw-arguments-official.json), [local per-case results](../byte-operands/receipt.json).

For the provider replay, use the original two-provider fixture directory and its source-matched inspector.

```sh
python3 paired-readers.py --exe "$EXE" --fixture "$FIXTURE" \
  --oracle ../after-runpath-frontier/needed-substitution/replay.py --out "$NEW_OUTPUT"
```

For the guest comparison, first run the existing x86 harness with the pinned upstream fixtures and sysroot. Then run the extra page-growth probe using those same inputs and that harness output directory.

```sh
python3 guest-tail.py --run "$GUEST_OUTPUT" --fixtures "$X86_FIXTURES" \
  --sysroot "$X86_SYSROOT" --qemu "$QEMU_X86_64"
```
