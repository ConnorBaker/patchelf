# One foreign path and dependency request

The executable candidate c74ac07f2b32c44af3942e2800eff3725d92179a starts from f27b60df. It handles the ordinary foreign ELF command combining `--set-rpath` with one or more `--add-needed` operands in either argument order. The source command first sets the path, then prints any requested NEEDED entries from the intermediate file, then adds the libraries. Its last step applies the existing publication checks to the whole candidate before writing to the requested destination.

An absent path can require the same mapped string pool to grow twice. The existing SONAME placement already reserves multiple complete names in one pool allocation. Both callers now invoke the same `reserveNeededNames`. The path caller reserves the counted path and the normalized dependency operands with their own terminators. It changes no SONAME row. If that placement fails it tries the ordinary class-aware path operation. Each source DYNAMIC role must retain its own ordered nonpath names through the intermediate file. The produced final role list must equal the independently reopened intermediate list with normalized NEEDED rows prepended. These checks preserve source-role differences within the selected readers' profiles.

## Reproduction

Compile `Storage.lean` against the candidate product imports with Lean 4.29.1. Its two theorems establish the actual `StringTable.lookup` of the path and of every enrolled dependency from the counted bytes passed to the allocator, including empty names and embedded NUL. The hypotheses mention the original pool and the request only. They characterize the storage supplied by the allocator. The general source-to-success theorem for the whole allocating public command is still open.

Run the focused test with the directory of compiled Lean imports in `LEAN_PATH`. `--editor` accepts the ordinary executable or a wrapper that calls `lean --run Run.lean`; identify which when recording results. Use distinct source and output paths.

```sh
python3 focus.py --editor "$EDITOR_UNDER_TEST" --lean "$SDK/bin/lean" \
  --packages "$DEBIAN_ZLIB_TREES" --guest "$QEMU_AND_SYSROOTS" \
  --client390 "$S390X_ZLIB_CLIENT" --clientarm "$ARM_LOOKUP_CLIENT" --out "$NEW_DIRECTORY"
```

The packages have the original `armhf/usr/lib/arm-linux-gnueabihf/libz.so.1.3.1` and `s390x/usr/lib/s390x-linux-gnu/libz.so.1.3.1` paths. The QEMU tree contains both `usr/bin/qemu-…-static` executables and the target glibc sysroots in the same architecture directory arrangement. The ARM client loads the supplied file, calls zlibVersion and looks it up by basename. The s390x client exits zero only when the linked zlibVersion returns 1.3.1.

## Eight command controls

`source-command.json` records actual Lean-interpreted flag commands and independent readelf/target guest observations on both architecture variants. The original package and an input whose sole SONAME tag was changed to an ignored OS tag both produce the requested RUNPATH, prepend the requested NEEDED, and retain the presence or absence of SONAME. All four emitted objects execute successfully with the added provider available in the requested directory. Withholding the provider makes all four guest probes fail.

Two originals per architecture limit the DYNAMIC records available before the end of the declared table. With two successive NULL rows the intermediate path stage succeeds and the dependency stage refuses; with one the path stage itself refuses. A pre-existing output sentinel and original input survive all four refused commands. In the successful cases, the separate stage output already holds the requested library bytes while its active NEEDED rows still equal the original rows. These tests use ASCII operands. They exercise source commands through the Lean interpreter, while the emitted target DSOs are run by the real guest loaders under QEMU.

The production delta adds 49 lines and removes 12 across two files. Three changed-source/entry modules were compiled in the private SDK import overlay. Independent broad suite, native editor and whole-closure claims belong to their own pinned source receipts.

The additional `neededSelector` theorem connects that resource to the producer's actual whole-entry scan. For every normalized requested name with no embedded NUL, `StringTable.findOffsetOf` on the combined pool returns an index whose actual `lookup` yields the requested name. It may reuse an earlier duplicate. The premise does not require a successful target read or a predefined index. This closes spelling discovery for the stored NEEDED step. Row capacity, byte ownership and publication are independent obligations.

Root ran both upstream 2b4b49d and the joined native Lean command 055b7bcb on the two original zlib packages with repeated and multiple additions. Both commands prepend the sorted set of *requested* names. A requested name already in the source, libc.so.6, appears again and both occurrences survive. All six emitted DSOs per editor executed in their guest. Withholding each newly named provider made ARMhf exit 21 and s390x exit 127. The two six-case observation files matched byte-for-byte; comparison fields cover names, order, exit status and provider withholding. Emitted ELF file identity is outside this comparison. The final native SHA-256 is fe514d163b2ccf96542a2970fe894681a1dedd184ead34965346f160eeb733bd. Root independently reproduced its 6,534 project compilation bindings from 84a74343. [Inputs and executable runner](multiple.py) · [Both editors’ results](multiple.json).
