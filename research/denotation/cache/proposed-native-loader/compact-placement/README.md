# Proposed loader on the compact cache layout

The joined producer at `3b5f6f9` passed all six controls on the same proposed loader. Both its source and emitted file hashes matched the corresponding earlier compact runs, as did provider selection, the exact-cache diagnostic and the number of earlier-directory probes. The joined executable has its own hash and evidence. [Final receipt](joined-final.json) · [Final raw lookups](joined-final-traces.tar.gz)

The native AArch64 Nixpkgs proposal consumed an exact cache note placed beyond a 16 MiB BSS. The requester’s expanded program table occupied a source padding window at file offset `0x440`. Its note started at file offset `0x20000` and object address `0x1030000`. The compact requester occupied 132,640 bytes. Its exported function checked every BSS byte for zero, wrote the last byte, and called the selected provider’s `zlibVersion`. [Requester source](request.c) · [Measured geometry, loader, producer and provider hashes](results.json)

| Same proposed loader and eligible requester | Earlier store directory | Actual selected provider and returned value |
| --- | --- | --- |
| Source without a note | Probed before finding zlib | Store zlib, `1.3.2` |
| Compact emitted note | Skipped. Loader logged the exact cached open. | Same store zlib, `1.3.2` |
| Source with environment override | Skipped | Override `libz.so.1`, `fixture-override-271` |
| Compact note with environment override | Skipped. No direct cached open. | Same override, `fixture-override-271` |

The application queried the loaded provider via `dlinfo`. The runner also required a successful open of that specific provider. The source and compact requesters used the same ordinary filesystem, earlier store directory, patched loader, matching libc and environment in each comparison. [Observed provider identities and exact commands](results.json) · [Raw strace and loader diagnostics](raw-traces.tar.gz) · [Application](../application.c) · [Historical consumer build](../README.md)

The original package witness `c533caae…` and its compact output `a45e5c80…` supply a second pair. Their RUNPATH contains an ordinary temporary directory. Although the compact file carries an exact candidate, the proposal’s store-directory eligibility rule sends this lookup through RUNPATH. Both processes opened the named `libfoo.so`, printed `Result is 46` and exited 46. The test provided only `libbar.so` in the auxiliary dependency directory, so `LD_LIBRARY_PATH` did not resolve `libfoo.so` first. Its compact PHT starts at `0xae8` and the output occupies 133,968 bytes. [Source/target identities, diagnostics and return codes](results.json) · [Independent geometry review](../../../../production-cli-parity/cache-placement/independent/README.md) · [Proposed consumer eligibility](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch#L182-L246)

Both outputs came from the frozen executable built from commit `69cfff8cef54f136bc243fe68e998a1f1d9b3142`. The six observations also passed in a separate extraction of the replay sources. A first harness attempt had incorrectly expected the historical program to return zero. The recorded run checks its actual success convention. These controls cover the proposed loader’s exact-note observation under the recorded policy and context. The proposal’s deployment status and broader loader obligations remain as documented in the [consumer study](../README.md).

## Replay

Run `python3 replay.py --help` for inputs. The four generated-store cases need a scratch directory, candidate patchelf, the built proposed loader and matching libc, a store zlib with its expected version, and another store library directory lacking `libz.so.1`. The extra pair takes the exact historical `--package-source` and `--package-libbar` together and needs the literal RUNPATH’s `libfoo.so` to be available. Each invocation creates fresh files and checks both the placement and the runtime observations. [Driver](replay.py) · [Recorded invocation and filenames](results.json)
