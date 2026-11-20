# Initial object retention and provider-dependent relocation

Changing the provider can legitimately change the post-relocation bytes of an `STT_OBJECT`. This finite i386 control demonstrates that distinction on the actual `eed16cfa` executable and the `4c55badc` object-retention candidate. Both accept the RUNPATH and NEEDED edits. Their emitted files are byte-identical between the two implementations for each tested command.

The executable exports a four-byte object `slot` at virtual address `0x3000`. Its file bytes and initial mapped bytes are zero. A real `R_386_32` relocation at that address refers to the undefined symbol `value`; its implicit addend is zero. Two genuine linked providers define `value` as 11 and 22, at different offsets. The guest writes the relocated `slot` word and its dereferenced integer in the **same process**.

| Actual command | Provider selected | Initial `slot` | Observed relocated `slot` | Dereferenced value |
| --- | --- | --- | --- | --- |
| Original RUNPATH `$ORIGIN/old` | `old/libchoice.so` | zero | `0x4083d000` | 11 |
| Set RUNPATH `$ORIGIN/new` | `new/libchoice.so` | zero | `0x4083d100` | 22 |
| Replace NEEDED `libchoice.so` by `other.so` | `old/other.so` (second provider) | zero | `0x4083d100` | 22 |
| Set the original RUNPATH again | `old/libchoice.so` | zero | `0x4083d000` | 11 |

All eight guest invocations per editor succeed: each file is executed normally and with `LD_BIND_NOW=1`. The addresses above are observed values in this environment, not invariant addresses or an ASLR claim. Separate loader `--list` invocations identify the provider files; they do not have the same address layout as normal execution. The correlated slot/value observations come from normal execution itself.

The actual candidate `ClassView.objectContents` returns the same result before and after each edit. It elects `slot` through both symbol tables, returns its four zero file bytes, and represents its all-zero initial mapped payload as `(4, none)`. `retainObjects` returns `.ok ()` on all three pairs. This is a successful check of the **initial image**, not a failed prediction of relocated contents. `Observe.lean` directly invokes those production definitions; it is not a second mapping implementation.

A useful retained observation here is the source-selected initial object storage, together with the applicable relocation recipe and its symbol reference. A RUNPATH or NEEDED request may change the environment used to resolve that reference. Requiring equality of every final relocated object word would forbid this intended provider change. Deriving equality of final words instead needs agreement of the relevant provider resolution and relocation phase as well as the initial bytes. This packet proves neither a universal loader simulation nor provider preservation. It also does not justify changing initial object bytes under a fixed provider: the earlier mapped-object counterexample remains a distinct failure.

The source pin, observer source/artifact hashes and tool hashes are in [pins.json](pins.json). [results.json](results.json) contains all emitted hashes, initial-reader outputs and guest observations. The compressed command ledgers preserve the actual readelf relocation/symbol declarations and commands. These are finite executions against existing compiled artifacts, not a new kernel theorem or a full compilation-binding audit. No production source changes are made by this packet.

`probe.py` regenerates the assembly, both providers and every executable in a fresh output directory. It needs no private fixture or existing output. With the candidate source at `4c55badc` built using Lean 4.29.1, run:

```sh
python3 probe.py --tools "$CROSS_BIN" --qemu "$QEMU" --sysroot "$I386_SYSROOT" \
  --editor "$PATCHELF" --lean "$LEAN" --imports "$CANDIDATE_IMPORTS" --out "$FRESH_OUT"
```

`CROSS_BIN` contains the i686 GNU assembler, linker and readelf. The script supplies their sibling `lib/aarch64-linux-gnu` directory as the host shared-library path. `CANDIDATE_IMPORTS` is the built candidate's `lean/.lake/build/lib/lean` directory. Replay the command once per editor to reproduce the matched comparison.

Two setup failures are preserved in the incident record. The first assembler invocation lacked its host `libbfd` search path. A longer same-provider RUNPATH control was refused by the old executable's null-symbol growth restriction, so the final identity control requests the original text. Neither failure supports a semantic or broader acceptance claim.
