# Production NEEDED integration comparisons

## Corrected legacy byte selection and the identical reduced executable

The native suite ran on `146ba2d1442bd6fc2f6182b2368ad958592621d3`, binary SHA-256 `ca34474b5bc005830a940f0a134d581befbb3e4fc772e7c6a1af70361c8401f0`. All 73 upstream host verdicts and all 79 local verdicts match the PowerPC64 join below, including its layout-dependent skips. The separate upstream invalid-ELF script still returns 1. Four x86 guest verdicts, continued guest executions, both PowerPC64 musl worlds, bounded storage controls and the twelve provider-owner records also agree. The earlier mixed PowerPC64 append plus NEEDED replacement remains outside the supported class. [Source-specific whole-suite and guest receipts](legacy-146ba2d-and-runtime-287bdfe.json.gz).

The legacy singleton now changes the dependency whose bytes begin in FF and leaves the separately present UTF-8 U+FFFD dependency intact. The edited file resolves the intended provider at runtime and exits 0. The same command on 97d7995 returned success after changing the other dependency. A leading `@` in the legacy destination still invokes the legacy argument-file convention; flag mode treats that replacement literally. The records include the exact argv byte strings and emitted observations in both grammars. [Byte-owner control](raw-owner.py), [command results](legacy-146ba2d-and-runtime-287bdfe.json.gz).

A second binary built at `287bdfe` compares equal by direct `cmp` over all 157,058,800 bytes and has the same SHA-256. The two source revisions have identical Git tree objects for `lean/tests`, `tests`, C++ sources and the native bridge, and the same Lean toolchain file. The recorded native results therefore transfer to that executable. This comparison establishes no claim about Lean proof elaboration at the reduced source. [Binary and input identity](legacy-146ba2d-and-runtime-287bdfe.json.gz).

## Bounded PowerPC64 path growth joined with byte-valued NEEDED

Production `97d79953664371c222aee240ed930119fb4425e9`, binary SHA-256 `eb6cde9347f6e61d051ca340f50c6f10d157812e432c53ad27148f3fd072253b`, preserves all 73 official and 79 local verdicts of 1fc1742 (64/0/9 and 78/0/1 respectively, pass/fail/skip). The separate invalid-ELF script returns the same status 1 diagnostic. The four x86 guest-script verdicts and all continued x86 executions agree. All twelve earlier native provider records and every preceding candidate raw-NEEDED record agree, including the legacy command's wrong-target case. [Full join receipt](ppc-joined-97d7995.json.gz).

On the big-endian PowerPC64 executable, both tested musl loaders resolve the required library after path growth and the prepared guest entry returns 42. The ten source controls, four mixed-backing probes and the separate runtime hash, version/metadata and partly file-backed NOBITS controls all reproduced their expected acceptance or refusal. The old path remains twice as a complete NUL-terminated string in the ordinary Lean output, compared with zero copies in the upstream output. This observable difference survives identical path readback and guest behavior. [Allocation profile and native controls](../foreign-occupied-path/README.md), [adversarial fixtures](../ppc64-tail-growth-review/README.md).

One additional guest starts at exit 127 with a path containing byte FF. Its only available provider directory is named by bytes ending in FE. Supplying that directory as either a literal or an argument-file operand produces the exact requested path and an executable that exits 42. The previous production binary refuses both requests before publication. Grouping that append with `--replace-needed libtest.so renamed.so` remains unsupported on this big-endian source. The joined writer returns `notLittleEndian` and preserves the destination sentinel; the C writer produces an executable that resolves the renamed provider and returns 42. [Cross-operation guest probe](ppc-byte-provider.py), [measured results](ppc-joined-97d7995.json.gz).

## Raw NEEDED operands on the flag entry point

Successor `1fc174237ddfb3333e5d37b916af3cd522b6434b`, executable SHA-256 `5812aec5a5bbcefe82e95e7c51d991b3d48db98e188448b90d8eb0e0cdbec9bd`, repeats all 73 official verdicts, 79 local verdicts, the separate invalid-ELF refusal, four guest verdicts, and the twelve earlier dual-reader/native results on the same inputs. Every official script and fixture hash agrees with 5318f52. The seeded property result, six continued strip guest executions and the extra page-growth guest execution agree. Holding literal operands fixed in one directory again yields identical files on the two directory-sensitive guests. The strengthened local case 58 passes this binary and fails its immediate predecessor. [Per-suite receipt and raw cases](raw-needed-1fc1742.json.gz).

Four independent flag requests discriminate the requested bytes in DT_NEEDED, runtime and linked GNU version-owner names and retain the ordered auxiliary fields. All four edited programs execute successfully in the selected native provider world. In particular an invalid byte FF and the genuine UTF-8 spelling EF BF BD name different libraries. A two-pool fixture maps two distinct invalid-byte source names to their respective stored suffixes. That case works on 1fc1742, while the pinned C writer leaves an invalid runtime provider reference. The public flag getter prints the emitted bytes for all four successful candidate outputs. [Independent source and loader checks](raw-owner.py).

The legacy singleton on this source still interprets text. Given one FF-plus-`.so` dependency and a second EF-BF-BD-plus-`.so` dependency, asking the legacy command to replace the first with ASCII `plain.so` succeeds and changes the **second** dependency. The same request through `--replace-needed` changes the first. For a destination starting with byte 40 hex (`@`), the legacy command tries to read a response file; the flag treats the destination literally. These are measured differences on the specified binary. [Exact input and output byte spellings](raw-needed-1fc1742.json.gz).

Replay from the original fixture with the two Lean binaries and upstream C. The inspector is pinned by its contents, and records store hex names throughout.

```sh
python3 raw-owner.py --parent "$PARENT_EXE" --candidate "$CANDIDATE_EXE" --upstream "$UPSTREAM_EXE" \
  --fixture "$FIXTURE" --inspector ../after-runpath-frontier/needed-substitution/replay.py --out "$NEW_OUTPUT"
```

## Joined reader and writer validation

The combined production source at `5318f528a7b2129a054d8ecabc9c42eb744eb044` produced executable SHA-256 `bad32d0342284861a7c35d949e7344fe83d74368e92bed554865040e8ddd5cac`. Its 73 official host verdicts match 87ac76c on every script with all 63 original fixture hashes and all nine tool hashes held fixed. It reports 64 passes and nine skips. The seeded property test completed 25 passes and six skips in 31 attempts. The separately run upstream invalid-ELF script returns 1 with the same `badShstrndx 65535 38` diagnostic as before; upstream C returns 0. The local registry reports 78 passes and one skip because the linker kept the version definitions in place. The baseline case 58 passes the candidate. The strengthened case 58 fails the baseline at provider offset 127 in a runtime table of size 127. Its exact source is available with `git show 5318f52:lean/tests/test-flag-maps.sh`, blob `55bf4f81b74f9a1911924169233e71a0d6239c25`. [Full matched receipts](joined.json.gz), [official runner](../run-parity.py).

All twelve provider controls on the combined binary produced correct independently decoded names and ordered GNU version auxiliaries, and ran in their corresponding exchanged or suffix provider worlds. The six shared-pool controls also pass on the baseline and C, including three cases with an actual retained opaque tag. On the six split-pool controls, both earlier writers lose the runtime filename, as described below. The candidate passed the requested OS ABI and search path observations in the grouped variants. The exercised requests use stored pairs and the enumerated readers. This evidence establishes finite public executions. [Inspector and requests](paired-readers.py), [per-case source, options, output and results](joined.json.gz).

The candidate and baseline also give the same four guest-script verdicts. The two scripts that pass use their working directory as a literal search-path or interpreter operand. Their initial runs in different directories therefore produced different bytes. Repeating both writers through exactly the same directory yields identical final files for both scripts. The other two scripts already produced identical output digests. Each continued strip/loader observation agrees. [Same-request ablation](same-guest-request.py), [per-stage results](joined.json.gz).

The baseline is the production executable at 87ac76c and upstream 2b4b49d. Both update ordinary DT_NEEDED and version-provider references in the shared-pool fixture. Their outputs execute in the provider world with exchanged names. On two split-pool sources, their replacements update the linked version filename but leave its runtime filename out of bounds. Each source reproduces under replacement alone, with a simultaneous OS ABI change and with a genuine new search path. The two extra requested fields are present in the emitted bytes. The tests re-read the outputs through an independent ELF inspector. They execute an edited binary in its native provider world only after the two provider interpretations agree with the expected transformation and the ordered auxiliaries survive. [Comparison](paired-readers.py), [fixture generator and inspector](../after-runpath-frontier/needed-substitution/replay.py), [complete baseline records](baseline.json.gz).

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
