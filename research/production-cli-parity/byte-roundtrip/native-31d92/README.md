# Joined ByteRoundtrip proof reduction and the ordinary native command

The clean default Lake build of `31d92f8f1bf5b4beed9c188e993aeba9688fe685` completed 306 jobs on Lean 4.29.1 with Cli 7802da01. A full byte comparison against the archived c326f2ba native passed. Both executables have SHA-256 `08fab0861f3363a70dd0646ae4ba89a1cf9a169a5fd120b91aa2bffe189ccbcd` and size 160,990,624 bytes. Every one of the 144 actual native link inputs has the same path-relative identity and digest.

Only ByteRoundtrip.lean changed relative to the c326 product tree (144 physical lines added, 604 removed). The source check binds 259 product/config inputs to Git and verifies both compiled Cli sources against their pinned Git blobs. The build ledger records the actual 156 module setups, 463 distinct imported facets and 9,115 facet occurrences. Every module kept the same transitive import names and assigned facet paths. Five compiled public proof-module files changed, as did three imported server facets. The eight differences are listed in transport.json. Neither Patchelf.Main nor its 142 imported modules depends on ByteRoundtrip. All 143 Main public facets match the prior build.

| Actual imported sources | Modules | Physical | Nonblank | Physical delta |
|---|---:|---:|---:|---:|
| Main | 143 | 33,323 | 29,861 | 0 |
| Library | 64 | 22,345 | 19,944 | −460 |
| Default-target union | 156 | 38,141 | 34,261 | −460 |

The native is the same complete process image. In the same external environment, the c326 receipt therefore applies to its 155 named outcomes (official 65 passed, nine skipped; local 80 passed, one skipped), the property run (25 passed, six skipped), and the package/guest results bound there. The suite and guest receipts were carried forward by executable identity. The prior source proof obligations and library facets retain their own source bindings. [Prior native suite and package controls](../../option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/native-c326/README.md)

Five ordinary cases were newly exercised on both executables. A versioned i386 executable reopened with the requested path containing a space in both RPATH and RUNPATH modes. Absent-dependency removal preserved the whole cached MIPS original. Removing libfoo with an empty REL targeting the deleted cached NOTE changed only sh_info in the reopened relocation header and printed the original dependency list before the edit. A live section link to the same NOTE refused with identical diagnostics and kept the output sentinel and mode 0640 intact. The fresh smoke records contain statuses, stdout, stderr and emitted SHA-256 digests.

Run `sh replay.sh RESEARCH_REPO EMPTY_STAGE SDK_ROOT CLI_CHECKOUT` with the pinned local Cli checkout, Lean SDK, verified-native cache and retired-experiments C++ reference identified in the prior receipt. The replay authenticates the old executable and C++ tool, cold-builds the actual product, compares native files in full, compares the compiler census and exercises the ordinary smoke cases.
