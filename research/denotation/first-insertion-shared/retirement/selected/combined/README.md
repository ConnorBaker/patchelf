# A compound RUNPATH and NODEFLIB edit on the selected source

On the GNU-linked AArch64 zlib client with a 32-byte-aligned DYNAMIC section, neither first SET nor first NODEFLIB can place one 16-byte row. The compound request can place two. The patch starts at selected source `5d147ccf3`. It realizes the two possible row orders in the interval immediately preceding the original table. The selected path and numeric writers still handle every case where they previously returned success. This experiment retires no writer. [Ordinary source patch](direct.patch) · [Prior-result laws](Inclusion.lean)

The executable and original-file constructor use the same resource. `precedingSpace` elects the section and program, establishes backing and permission in the source page sizes, computes the enlarged extent and header assignments, and identifies retained file ranges. `RowSpace.assignment` checks the requested encoded rows against those ranges and returns the actual writes. The current string-pool writer shares its three owner fields with both new directory assignments. After writing, the program re-elects the final interval, checks it against the reserved file extent and virtual address, then reads the enrolled original and final objects at that elected interval. An earlier build used the proposed interval as the original root even when the final reader might have elected another. [Source](direct.patch) · [Constructive file and reader conditions](Source.lean)

## Which phase failed?

The ordinary command tries its existing SET and NODEFLIB actions first. A failed SET can use the joint assignment before printing dependencies. A failed NODEFLIB can use it after the path-phase output has already supplied the printed dependencies. Both compare the successful NEEDED listing of that phase’s actual file with the listing of the proposed file, regardless of whether printing was requested. Failed fallback preserves the earlier error. The pure inclusion statements concern each of the two rescue calls. The public file theorem concerns qualified requests and quiet argv; general IO trace refinement for arbitrary multi-file invocations remains open. [Main and selection](direct.patch) · [Inclusion](Inclusion.lean) · [Public theorem and tests](../shared/joint-source/public.md)

Seven source variants produced 264 ordinary file-edit invocations across selected native `6d44a488`, candidate `16806d98`, and historical joint native `9c24dad4`. With zero spare rows at alignment 32, selected failed SET before printing NEEDED. With one spare row, each edit succeeded alone and selected failed at the second phase after printing all three dependencies. The candidate succeeded on both. Quiet, reversed argv, path-only print, needed-only print, and both prints yielded the same compound file for each successful RUNPATH comparison. On the aligned source, the build and command produced the historical bytes, retained the debugger word in its original position, decompressed through the private versioned provider, failed without that provider, and required explicit libc supply under NODEFLIB. An enrolled first prefix byte of 29 selected the path-first order. A byte of 251 selected the flag-first order. A byte of zero refused both. The ordinary prior-success package still succeeded here while the historical joint executable refused it. Other sources give the historical executable standalone successes unavailable in the direct candidate. [Source, operations and checks](compare.py) · [Complete process and file observations](package.json.gz)

## What a second edit should retain

The one-spare original distinguishes two desirable observations. Reusing the very same `RowSpace` on the actual successful SET output, with only the missing flag, yields the historical joint command’s bytes exactly. The two-row construction from the original kept the original debugger address. The single-row construction kept the SET output’s compiled path and debugger address. All edited rows below give the same named RUNPATH and all five files print the same NEEDED lines. Every version decompresses its private payload with the appropriate library supply. [Single assignment](PhaseFlag.lean) · [Package probe](phase.py) · [Addresses, hashes and native readings](phase.json)

| File | Absolute debugger operand | Compiled / elected path present | Compiled / elected NODEFLIB |
| --- | ---: | ---: | ---: |
| Original | `0x4101e8` | 0 / 0 | 0 / 0 |
| Ordinary SET | `0x4101f8` | 1 / 1 | 0 / 0 |
| Two rows from original | `0x4101e8` | 0 / 1 | 0 / 2048 |
| One row from SET output | `0x4101f8` | 1 / 1 | 0 / 2048 |
| Historical joint command | `0x4101f8` | 1 / 1 | 0 / 2048 |

The guest reports `same_slot=1` in every row. Its two runtime searches begin at the compiled and elected roots of the **current** file. Comparing the debugger operand’s address between files exposed the difference. The two constructions establish a choice of observations on these layouts. A general impossibility result would have to exclude other assignments as well. [Guest source](../../client.c) · [Independent address calculation](phase.py)

## Source theorems and maintained cost

The sufficient original-file condition runs the shared placement resource once and projects reads through its proposed writes. A successful offer determines the inner operation’s exact output, ordered path and flag insertion, retained non-pool operands and names, elected objects, original debugger address and declared alignment. The debugger reader currently covers the enrolled ELF64 little-endian AArch64 main program. The first physical order tried is the one covered by this constructor. Seven of fourteen RUNPATH/RPATH predictions on the seven originals qualified and all seven gave the command’s exact bytes. The flag-first subscriber was a working command outside that sufficient condition. The public theorem lifts qualifying results to the actual input/output file command at both refusal phases. Its associated comparison records additional admissions outside the public qualifier. [Source theorem](Source.lean) · [Native predictions](package.json.gz) · [Public wrapper](../shared/joint-source/direct-public.patch) · [Public scope and replay](../shared/joint-source/public.md)

| Maintained scope | Direct | Historical |
| --- | ---: | ---: |
| Ordinary Lean | 4,267 lines | 4,312 lines |
| Editor, registered proofs, adapters and build support | 7,618 lines / 433,057 bytes | 7,698 lines / 438,311 bytes |
| With shared word reader and original-file constructor | 7,793 / 443,818 | 7,912 / 451,361 |
| With matching public file theorem as well | 7,985 / 454,685 | 8,107 / 462,389 |

The selected baseline is 7,535 lines and 428,611 bytes. Including the separate direct compatibility comparison adds 36 lines and 1,679 bytes, bringing its total to 8,021 lines and 456,364 bytes. The comparison does not establish equal admission on all originals. The registered FlagFile theorem initially failed on the new ordinary caller. Adding one simplifier argument restored it at zero additional lines and 24 bytes, included above. An independent cold 136-job build and fresh check confirmed all 37 registered names with their pinned statements and permitted axioms. [Complete costs, measurement categories and experiment adapters](cost.json) · [Registry correction](registered.patch) · [Independent qualification](qualification/)

Run `python3 -B replay.py result.json.gz` to rebuild, check the proofs and replay the three executables. Existing matching selected and historical natives can be supplied with `--selected` and `--legacy`. The separate one-spare assignment is reproduced with `python3 -B phase.py result.json SELECTED CANDIDATE HISTORICAL` on the same GNU/ELF64 package environment. [Replay](replay.py)
