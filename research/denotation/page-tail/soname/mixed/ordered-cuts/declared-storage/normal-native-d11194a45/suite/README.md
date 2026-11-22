# Native verification of declared DYNAMIC storage

Runtime and unchanged test tree at d11194a45377c8ad22f607ec3401e7c16eb21619. The comparator is the selected 92d3438f executable. The archive was decompressed and rehashed as 301d185fffaee3da2342a61c22d9dbd75d58fe49202905b8cafa1931538ae3b8. No second product build was used.

| Native gate | Result |
|---|---|
| Upstream 2b4b49d3 | 65 passed, nine skipped |
| Repository, exact incumbent 91 named cases | 90 passed, one skipped |
| Property, seed 20261119 | 25 passed, zero failed and six skipped in 31 attempts |
| Installed 42 | 41 exact outputs and the same one refusal |
| 29 incumbent mixed commands | All 29 succeeded, with identical complete case records |
| Other incumbent probes | 17 path/counted commands, 16 object watches, 12 interior self-readers, 20 page/ZIP, 18 option, nine Nix scanner, four cache and four foreign controls agree |

The sole local skip was version-section-references, where the linker did not relocate the version definitions. summary.json and suite.json.gz contain the named skip list, byte and diagnostic comparisons, fixture and tool hashes, and timings. The 29 command records were acquired from the native owner's single run and independently compared against the prior records. Stock libzstd and the OS40 witness each retained the selected package behavior in four relocated/preloaded contexts.

The genuine GNU-assembled ELF was regenerated from the selected repository fixture. Its exported object starts at DYNAMIC+120. The input section and program both span 240 bytes, with 160 bytes of active rows including the first NULL. The test independently decoded both DYNAMIC extents, traversed the linked symbol table to elect the named owner, compared the complete declared byte sequence, and read the complete runtime object using a new glibc process. Both program activation and file validation were checked on successful core outputs.

| Original object width | Selected 92d | Candidate d111 | Emitted section / program bytes |
|---|---|---|---|
| 1, 8, 39, 40 | Success | Identical complete output | 160 / 160 |
| 41 | Refusal | Success | 176 / 160 |
| 96 | Refusal | Success | 224 / 160 |
| 120 | Refusal | Success | 240 / 160 |
| 121 | Outside original declared section | Same refusal | No file written |

Three additional width-41/96 originals contained nonzero inactive storage at DYNAMIC+160, +160/+200, or +167. All three candidate outputs preserved the requested path, original runtime object and actual bytes, including the byte at +167 outside the width-41 object but inside the retained rounded granule. Across the 11 original controls, four incumbent successes remained byte-identical, six refusals became successes and one refusal remained. Each successful output matched the final interpreted command's exact SHA and its fresh executable process exited 53. Upstream also exited 53 after editing these files, but changed the object's first byte from 44 to 79. Width 121 is outside the declared section even on the upstream output.

Changing the owner's st_shndx distinguishes original object ownership from coincident file geometry. NULL and NOBITS peers preserve the prior output and warning, while the marked NULL and intersecting PROGBITS controls still refuse without committing. Both moved-marker input files now succeed on the *ordinary* command, which keeps DYNAMIC at 408; the emitted file hashes agree because the second mark lies outside the retained output granule. The separate internal plan that actually moves DYNAMIC admits equal destination bytes and rejects unequal destination bytes; it also refuses a section/header collision. Those injected plans are not outcomes of the normal writer. The independent GOT and string-directory overlap mutations in candidate-width.json.gz are invalid source layouts with validation status 5. Both normal candidates refused each with no publish.

The permission tests measured the mode **before any chmod of the result**. Under umask 0002, an absent successful destination was created at 0775 and exited 53. A preexisting 0751 output kept that mode and exited 53. A preexisting 0644 output stayed 0644, still validated and loaded with glibc, and returned EACCES on direct exec. Both source and original object were preserved. At width 121 both existing sentinels kept bytes, mode, inode and nanosecond modification time, and an absent output remained absent. No general atomic write property follows from these trials.

Use `python3 replay.py named` or `python3 replay.py installed` with the standard fixture kit. `python3 reproduce-width.py REPO EDITOR VALIDATOR OUT.json` rebuilds the original ELF and repeats the file and runtime observations. The two intentionally overlapping inputs are kept separate from the 11 valid fixture controls. The temporary path in a validator error can differ between invocations.
