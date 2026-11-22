# Native suites and ELF consumer behavior on the ordered path-row search

Runtime `92d3438f49baacc790ba956b413263961a70aa20`, test tree `7a53c74723f3b0125bf7fb044e95654a0b43e1d4`, native SHA-256 `9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981`. The comparator was the archived selected 75e executable. One normal product build supplied the by-value executable and four foreign-source probes. The archive was decompressed and rehashed independently.

| Actual coverage | Result |
|---|---|
| Upstream 2b4b49d3 | 65 passes, nine skips |
| Normal local suite | 90 passes, one skip across 91 cases, including strengthened case 77 |
| Property test, seed 20261119 | 25 passes, six skips in 31 attempts |
| Installed 42 | 41 exact selected outputs. The same glibc loader refused with identical diagnostic |
| Mixed path/SONAME commands | 29 successes, previously 25. Of the 25, 20 wrote identical files |
| Additional 17 paired path commands | Eight previous successes, six new successes, three unchanged refusals |
| Interior 700-byte self-reader | Twelve identical outputs, all reopened and executed successfully |

The installed corpus took 21.36 s; the matched named run took 53.86 s. All named statuses, tools, fixture digests, invalid ELF diagnostics and skips matched the selected comparison. The only local skip was version-section-references, where this linker did not relocate version definitions. The test child adds 56 lines in the existing case 77 fixture. The shipped source changes two files, +62/−19 lines. The recorded skips and costs are in comparison.json.gz.

**The additional accepted outputs preserve the byte that the original program reads.** The ordinary native command on original f71b36ae… wrote 67,113 bytes, SHA 78b9196a…, at row index 7. A new Linux process exited 53; fresh glibc reads of _start and sampled returned 44 and 0. This is the exact image from the independent nine-cut witness: the other eight placements fail its object-read condition on this original. The test suite executes three actual source-dependent choices in case 77; it does not count nine constructed choices as nine native commands. In the extra 17, the previously successful trailing case changes bytes while preserving main 53 and object readings 29/0. Mixed long and short requests and the two duplicate-path controls now succeed. Forced mixed, invalid-index and unterminated-table requests retain diagnostics and sentinel destinations. The real counted `@file` operand contained new, NUL and hidden. Both natives wrote identical 2,049-byte files, SHA bf78f8bb…, with the entire counted spelling at offset 341 and a printed path of new. [Nine-placement observations](../../interior.log)

Among the native owner's 29 mixed results, the duplicate SONAME request and three dependency-alias requests now succeed. The four new results were validated and checked through their linked and mapped roles and fresh applicable loader or main. The five earlier successes with changed file identity retain all enrolled meanings and file lengths. For the representative base RUNPATH command, the parsed PT_DYNAMIC actually moved (29,44) from ordinal 8 to ordinal 2; every other non-null row and its relative order remained identical. The full active-row sequence is in runpath-order.json. The other four diff records measure file identity rather than asserting a complete positional equivalence. The native owner's full 29 and our separate delta are the same run, counted once. [Command matrix and controls](../)

The independently mapped and declared NOTE bytes, ambiguous-mapping refusals and sentinel/print behavior in case 59 matched selected. So did the 20 activation/ZIP and 18 option/alignment controls (temporary debug paths normalized), nine genuine Nix scanner observations, four cache-boundary outcomes, all 16 literal/counted object controls, four foreign readers, and the four relocated package contexts on each of stock libzstd and the OS40 output. All 12 self-readers retained precisely one record at offset 70480 on both EOF variants. These finite runs establish no universal equivalence of DYNAMIC row positions.

Use `python3 replay.py named` or `python3 replay.py installed` with the normal recovery kit. `native-extra.py EDITOR OUT.json` replays both first-NUL and counted storage reads and the 17 independent process probes on a supplied executable. The normal-suite property is included in the named run, not an extra group of 31 named tests.
