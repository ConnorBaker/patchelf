# Native ordinary commands on e3ba641f

Candidate e3ba641fd944f9e48de95ee4594f7dac63df1f21 fixes the host Ubuntu libz SONAME/unload observation and all 35 ADD package controls. Four previously passing repository tests and four installed FORCE RPATH commands now refuse. The selected product for this comparison is 03b09da906d44a3eadba7d2dd90a16b68e1f7c63 with runtime 92d3438f49baacc790ba956b413263961a70aa20. d111 appears only as a historical comparator. The four refusals have upstream output files satisfying the requested path and both initial LOAD/DYNAMIC tail readings. Individual source-enrolled imports and full package observations require separate checks.

| Population | Selected native | Candidate native |
|---|---:|---:|
| Upstream 2b4b49d3, 74 named tests | 65 pass, 9 skip | 65 pass, same 9 skip |
| Repository, 91 registered tests | 90 pass, 1 skip | 86 pass, 4 fail, same 1 skip |
| Seed 20261119, 31 property attempts | 25 pass, 6 skip | 25 pass, same 6 skip |
| Installed ADD, 22 Nix and 20 Conda originals | 42 success | 42 success |
| Installed FORCE RPATH, same originals | 41 success | 37 success |
| Constructed ordinary ADD contexts | 31 success, all return process status 0 | 35 success, 31 return original 53 and 4 return original 133 |
| SONAME on 14 originals with a fresh output or refusal sentinel | 11 success | 12 success |

The single normal Linux AArch64 build produced native SHA-256 0643891ecb5debd27a623f38e3878f3bc18a6464dc101f43df263fa10bea692a. This lane independently hashed the executable and its decompressed permanent archive. The archive is under ~/.cache/patchelf-research/verified-native/ followed by that digest and patchelf.zst. The selected native SHA is 9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981. The producer's normal source, compiler bindings and 29 mixed controls are separate from this suite.

## Reproducing the failures

Run `python3 first-failures.py SELECTED CANDIDATE` here. The four independently regenerated, compressed ELF input members each reached the first failed command of the unmodified test. The replay checks the full argv, exit, stdout, stderr, output hash, original SHA and refused destination timestamp. The complete selected scripts also ran separately in the same environment. The test tree 4ffbd62a9f885899ed2610c8ea82d8ca6403b7a0 matches the selected test revision 7a53c747. The harness initially stopped at the script fingerprint when given the older code-only test revision. The corrected full run used the selected test revision as its baseline and verified the fixture, script and tool hashes.

| Test | First rejected operation | Candidate diagnostic |
|---|---|---|
| 56-cli-flag-driver | Add zz, aa and zz to the ordinary compiler-built sample | DYNAMIC advance needs independent tag meanings and a single root |
| 59-program-path-bytes | Grow the path to /new/ followed by 550 q bytes and add libc.so.6 on the nonoverlapping NOTE control | initial LOAD tail overlaps an owned output |
| 60-cli-path-occurrences | Set SONAME changed, force RPATH /s, add DEBUG and set NODEFLIB on the two-path original | initial LOAD tail overlaps an owned output |
| 61-cli-program-roles | Add libc.so.6 while PT_DYNAMIC extends over the relocated pool, on the original exporting answer() = 47 | no ignored DYNAMIC word in backing |

All four candidate commands returned 1, printed no stdout and retained the baseline sentinel and modification time. All four selected commands returned 0 with empty stdout and stderr. The prior official suite passed the same 65 tests and skipped the same nine. The local skip remains version-section-references. suite.json.gz records the complete tests, skip logs, source tree and fixture hashes.

## Installed files and fresh package processes

On all 42 original files both native ADD editors prepended the exact requested dependency at the linked and mapped DYNAMIC, retaining the remaining ordered string roles. Candidate output matches all 42 earlier 106c VM files by SHA, 27 selected outputs and zero frozen C++ outputs. The selected and candidate package variants loaded the private provider returning 917 alongside ten independently called installed DSOs. Their original APIs matched, and the withdrawal control failed to load that provider. add.json.gz, dso.json.gz and the two contexts ledgers record individual observations. The forced RPATH request was a separate command on the same 42 originals.

The new refusals were on Nix libgcc_s and Conda libffi, libz and libuuid. On the actual selected outputs the source-relative check found changed original LOAD spans of 456, 1164, 8 and 60 bytes respectively, under both Linux main and glibc dlopen interpretation. C++ published the requested RPATH and preserved every enrolled initial LOAD and inactive DYNAMIC span in these four controls. Both source and candidate refusal sentinel remained intact. Of the 37 successful candidate RPATH commands, 36 matched selected bytes; Conda libexpat changed and now preserves the eight-byte source span. The Nix loader refusal predates this candidate. rpath-differences.json.gz contains the independently repeated string, span and status observations and exact output digests. rpath.json.gz carries the full original path roster.

The separate host Ubuntu libz 1.3 SONAME control is outside the Nix/Conda corpus. After the edit the selected product retained the correct version/CRC but returned initial word 3931363035353639 and unload callback 0. The candidate restored the source word 0000000000000000 and callback 1, retained the debuglink and met the by-name lookup check. The three cap controls at 128/256/257 matched those application effects on both editors despite distinct output bytes. Those three and host libz had previously refused on the experimental 49b route, yet all four were already accepted by the selected native. Of the fourteen matched original SONAME commands, orig160 is the only new acceptance over the selected product; huge and orig96 retain their refusal. The two refused sentinels and five successful files match selected output bytes. The seven-file fresh-process comparison is in soname-lifecycle.json.gz.

The four foreign controls used the source-matched normal Lean module for the original byte observer and the shared native executable for each ordinary invocation. No additional AOT build was used. The installed files and compressed native remain at their established locations. Measurements in this packet are finite comparisons and record the dependencies installed on this host.
