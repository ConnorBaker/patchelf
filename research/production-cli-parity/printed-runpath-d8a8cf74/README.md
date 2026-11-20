# Actual suites for standalone search-path assignment

On frozen `d8a8cf74397d48be58cefd4e5a21d322035e7806`, the AArch64 host upstream suite gave **64 passed, one failed and nine skipped**. The full local suite gave **75 passed, four failed and one skipped**. On its predecessor eff4ee60 the same cases gave 65/0/9 and 79/0/1. The upstream script SHA-256 values, fixture and tool digests, local inventory and new source bindings were checked against the frozen inputs. Repository case 66 still passed. [Per-case results](receipt.json.gz) · [Predecessor](../printed-runpath-eff4ee60/README.md)

| Regression | Observation |
|---|---|
| Upstream property-rewrite | Seed 20261119 failed case 26. The C++ bfd PIE had already undergone replacement of libdep.so.0 with dep.so.0. Setting its recorded path then refused with “short spelling requires supported non-version consumers.” The script recorded 24 pass, one fail and five generated skips. |
| Local 59-cli-resolution-cache | For `--force-rpath --set-rpath '$ORIGIN'` on a cached $ORIGIN source, the new output lost the expected cache descriptor. |
| Local 59-program-path-bytes | Setting the path to libnew.so produced the correct decoded path and empty NOTE descriptor. The obsolete marker remained physically present even though the NOTE read none of its bytes. |
| Local 65-cli-runpath-operands | On the native first-NUL @file case the printed path was empty as requested, but the file no longer contained the expected complete raw operand followed by NUL. |
| Local version-path-cleanup | An in-place-sized request to set /lib left the old Nix store spelling physically present. The assertion failed before the test reached its version lookup on this output. |

We replayed the exact failing property request against the same preserved intermediate input and the three native editors. Upstream C and eff4ee60 both succeeded, printed the requested value on reopen and ran with the fixture providers to print 42. The new editor refused and preserved the sentinel destination. The archive contains the intermediate ELF, its libraries and the original operation log. [Matched results and diagnostics](regressions.json.gz) · [Replay input](case26.tar.gz)

Of 52 comparison commands on 13 sources, 21 changed an exit, diagnostic or emitted digest. For standalone and print-plus-set forms, four split-pool/name inputs gained success. Both set forms on apt.debug newly refused with “unterminated runtime DYNAMIC.” Bytewise differences alone leave a claimed semantic regression open. The separate OS ABI checks, foreign raw prints and native provider checks agreed with the predecessor. [All command differences](regressions.json.gz)
