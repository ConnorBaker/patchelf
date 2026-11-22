# Pointwise cleanup on the moved libzstd pool

For the selected moved cleanup, write byte 88 at every byte in an enrolled obsolete path occurrence outside all retained read spans. Keep the incoming byte everywhere else. The terminator is outside its own occurrence. This rule predicts the two disjoint writes around a single live interior byte. Keep the production contiguous writer. The direct one-byte implementation gives the same certified bytes on this source profile and increases the cost of checking write permissions.

## Original resources and result

The matched source is product `74a206848`. The parent qualifier acquires original path roles, projects the raw move and enrolls complete old path spellings in the old and copied pools. Both versions use the same ordered version, object, dynamic and live-name readers. The pointwise schedule checks incoming bytes and through-NUL bounds for enrolled occurrences using those original assignments. It checks the original-source permission for its own singleton words. It never reads future cleaned bytes to admit the source. Admission equality for every ELF or every previously certified input remains unproved.

`Pointwise.words` enumerates occurrences and emits a one-byte word at each unprotected byte. `Pointwise.codes` characterizes its assignment everywhere, including overlapping occurrences. `Pointwise.usable` derives existence of the licensed incumbent contiguous schedule with the same entire resulting byte array. `Moved.Result.meaning` exposes that common array as `Pointwise.realize`. The dense mathematical array occurs only in the erased proof. The optional independent site reader checks enrollment, bounds, incoming spelling and absence of another occurrence covering its terminator. It gets its byte equation from the result. No extra proposed-output value test remains there. The result's exposed word list now contains singleton words.

The actual reached equation remains `CLI.moveOrdinaryPool` through raw construction and `MappedPathSet.cleanup` into the existing continuation. Subsequent publication checks retain their own premises. A protected span retains its elected value. A completed scrub of a spelling already made of X bytes can leave every byte unchanged.

## Installed file and controls

All seven original sources produced the complete bytes of the selected normal FORCE command. Each original remained unchanged. The old physical site and copied site of the installed library start at 44,014 and 997,918. Both incumbent strings are eight bytes plus a terminator. The finite controls and full digests are in [cases.json](cases.json).

| Source | Copied site before its terminator | Changed bytes in whole file, raw to clean |
| --- | --- | ---: |
| Installed libzstd | XXXXXXXX | 16 |
| Adjacent live SONAME | XXXXXXXX | 16 |
| Live SONAME suffix | XXXIGIN/ | 11 |
| Static object owns suffix | XXXIGIN/ | 11 |
| GNU version auxiliary owns suffix | XORIGIN/ | 9 |
| Incumbent XXXXXXXX | XXXXXXXX | 0 |
| Static object owns only the interior I | XXXIXXXX | 15 |

The last case narrows the same declared object from five bytes to one. Both neighbors are scrubbed, so a prefix-only scrub fails. Its 1,103,584-byte output has SHA-256 `ec458ccfaf7c7a6ae0a492ba402361da6a9579b8be6b916ef4d145b787038156`. Independent review kernel-checked the site theorem and reproduced that output.

## Complete caller cost

| Root | Prior modules / physical lines / distinct edges | Pointwise | Extra lines |
| --- | ---: | ---: | ---: |
| MovedCleanup | 178 / 36,046 / 389 | 184 / 36,488 / 396 | 442 |
| MovedSites | 179 / 36,119 / 390 | 185 / 36,573 / 397 | 454 |
| CheckMoved | 180 / 36,135 / 391 | 186 / 36,589 / 398 | 454 |

The six new proof and implementation files total 433 physical lines. Adapting the core contributes nine more. The site interface contributes another twelve. The full driver binds 624 facets and has 401 direct edge occurrences. Production code removed totals zero lines. Direct evaluation skips the scalar run-state loop, temporary region slices and per-region replacement templates. Its compatibility proof still reaches the original loop through the real production caller. The same loop following the moved-only branch in `MappedPathSet.cleanup` also serves unmoved edits. Other writers call `rewritePathRange`. Removing either from the package requires a wider behavioral argument. The common live-reader acquisition and original-source write permissions remain necessary for this certification.

On installed libzstd the incumbent scans 18 positions including two end sentinels and emits two eight-byte words. The direct implementation considers 16 bytes and emits 16 words. The original permission decider visits every retained span and candidate word, with a disjoint-range shortcut. This changes the 14,290-span pass from 28,580 to 228,640 span/word pairs. `emit` receives two versus 16 copy operations. The benchmark applies each result to the same raw buffer and compares the entire result. A copy-operation count does not imply an equal count of full-file allocations.

The following are median milliseconds of six measurements per implementation, interleaved in ABBA order in one Lean 4.29.1 AArch64 VM. Reader acquisition is shared and excluded. These measurements describe this installed fixture and this run. [Measurement code](Bench.lean) · [Raw nanoseconds](bench.log)

| Stage | Contiguous | Pointwise |
| --- | ---: | ---: |
| Construct words | 31.48 | 31.44 |
| Check original-resource permissions | 10.70 | 59.14 |
| Emit and compare entire array | 0.118 | 0.116 |

Run the parent replay with the same SDK, libzstd and optional pinned native archive as the parent packet. Add `--pointwise` to rebuild the source proof and run all seven controls. Add `--case interior` to run the distinguishing control alone, and `--timing` to rerun the matched timing loop. The timing harness is outside the proof closure.
