# Native regression and package observations after repairing NOTE preservation

Runtime 75e2eee5691fabf1489d7eff1a3720f510f21cdc and exact test child 28926fe2c8d856c855db45739565c06aff1fa5db were exercised with the single authenticated AArch64 executable in archive.json. The comparison uses the selected 3e473afc native and the separate rejected 286e0e4b packet. Only the strengthened case 59 changed from the 95085f2e test tree.

| Actual command set | Outcome |
|---|---|
| Pinned upstream 2b4b49d3 | 65 passed, 9 skipped |
| Repository suite, 91 cases | 90 passed, 1 skipped |
| Property harness, seed 20261119 | 25 passed, 0 failed, 6 skipped in 31 attempts |
| Installed native command on 42 original files | 41 published byte-identical to selected, one identical loader refusal |
| Compound path and SONAME requests | 25 successes and four protected refusals. Selected 3e admitted 12 of those 25 |
| Interior self-reading executable | All 12 publications matched 286 bytes, preserved the unique 700-byte record at 70480, and printed the requested record in a fresh process |

The full named suite took 46.35 s and the installed corpus 16.74 s on this host. The only local skip was version-section-references because this linker did not relocate the version definitions. The nine explicit upstream skips, complete scripts, fixture and tool hashes, and exact invalid-file statuses are recorded in suite.json.gz. Both changed upstream-sensitive cases 60 and 77 passed, including the no-trailer/one-zero EOF and SONAME/printed-name controls. No previously passing case was removed. The parent’s 286 local case 59 failure is preserved at a461bc28.

Case 59-program-path-bytes now passes in the normal runner. For both shifted-VA NOTE sources, including the original 35-byte descriptor and the empty descriptor, changed requests refused prior to writing. The targeted readback includes same-path byte identity, unchanged sentinel/mode, source and alternative file and loaded NOTE bytes, and stdout on failure. Bare SET omits the earlier “op precondition failed” prefix. The printed path/needed combination retains the earlier mapping diagnostic. SONAME still prints the original libnew.so before its later check refuses, now reporting that the cache edit changes mapped NOTE meaning. These are real diagnostic changes despite restored statuses and protected files. On the two original sources the actual glibc callback does not recognize the deliberately shifted record. The explicit alternative at pool index 272 changes 13 file bytes and preserves both source-observed byte intervals. That construction and the ordinary refusal have distinct domains. See note.json and the original alternative construction in the 286 packet.

The installed data, including upstream results, retained readbacks and lazy/immediate binding, exactly matched the selected comparison after removing only the editor digest. The stock libzstd output recovered the selected SHA 7cb3bc1b3985de149b016e8d6732fa12085b5ddd4c905a8439e820f6fe3362ee. Four relocated/preloaded package trials on those exact bytes confirmed the expected providers, ZSTD 10507 and a 15,000-byte roundtrip. One Nix loader refused with its selected diagnostic. The separate OS40 file was also loaded in four package contexts.

The 29 mixed requests preserved all of 286's admitted and refused states. Only named-dead/path-only changed output identity relative to 286, returning selected bytes. Duplicate/both and three dependency alias requests refused, with sentinel protection. The 20 activation/ZIP/hash cases and all nine genuine named-cache scanner cases match selected 3e byte for byte, including the damaging exported-cache refusal. All 18 option/alignment observations agree after removing temporary paths from stderr. The four historic cache cases, sixteen literal/counted object commands, four foreign reader controls, alternate-pool boundaries, duplicate arguments and mixed BSS controls also reproduce the selected outcome. The native owner's write/chmod event and late-failure tests have separate evidence; this suite does not certify those effects.

Replay the named runner or installed commands with `python3 replay.py named` or `python3 replay.py installed`. See the adjacent 286 packet and the finite request and callback records for original fixtures. An upstream skip and a protected refusal are counted separately from a pass.
