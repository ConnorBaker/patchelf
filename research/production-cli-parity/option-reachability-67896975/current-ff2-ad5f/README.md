# Current ordinary operation coverage: ff2af8d2 and ad5f

On 2026-11-21 the actual upstream remote `master` remained `2b4b49d36b62690860414dd127f567be4f1f3208`; no `unstable` branch was advertised. Its 34 normal option spellings all occur in the selected `FlagArgs` parser. This is recognition coverage, not whole operation or interaction parity. The selected integration is `ff2af8d22`, executable sources `12b5c9f2` (native `67ab9340…`); the joined comparison is `ad5f4ea9` (native `6ecf8487…`). Their only product difference is GrowEOF. [Source hashes](sources.json), [normal native results](results.json).

The earlier [34-option matrix](../README.md) remains a useful caller map. Its interpreter-growth and MIPS DEBUG refusals are historical: later [interpreter](../../interpreter-path/grouped-mips/whole-1f7b21e5/README.md) and [DEBUG](../../add-debug-tag/mips-native-35d369e2/README.md) implementations superseded those particular claims. The primary parity README's first paragraph still names an older selected integration; use the controlling current plan and this source-bound record rather than transferring its revision label.

| Surface | Actual current reachability and remaining obligation |
|---|---|
| NEEDED print/remove/replace/add and SONAME | Normal typed and class-selected branches exist. The replay below checks removal before/after cache creation. Existing stored-pair proofs and foreign finite tests do not certify all compositions, version providers, symbol lookups or arbitrary mapped aliases. Simultaneous SET/provider replacement is a separate active owner and was not repeated here. |
| Resolution cache | Typed ELF64 little-endian build/invalidation exists; foreign changed dependency edits demand source cache absence. Construction and invalidation are distinct missing domains. Six passing official host cache scripts do not establish foreign-class support or cache-enabled loader consumption. |
| Interpreter, OSABI, stack, NODEFLIB, DEBUG | Existing normal operations, later interpreter growth and MIPS DEBUG reachability, host suites and separate foreign controls supersede the older broad refusal claims. No new universal mixed-command theorem is claimed. |
| Symbol rename and version clear | Clear has class/endian-selected support and source-useful fixed-table laws with object constraints. Rename has separate selected-role/name/hash/lookup controls. Parser recognition or the host rename script does not prove arbitrary foreign rename, interposed runtime symbols or every compound. |
| Paths including ADD/shrink/remove, page policy | SET has newer specific source/public proofs, not a proof of this entire family. Shrink uses filesystem visibility, machine and allowed prefixes; ADD/SHRINK read old paths. Existing repeated-edit, nonpath/version/relocation, Nix scanner, note and opaque-data controls are separate retained observations. |
| `--no-sort`, old sections, debug, output, multi-file | Recognized. No-sort remains a layout-control audit obligation: `runFlags` supplies no sort switch. Old-section and debug domains have source-specific controls. Publication success, changed bytes, executable mode and multi-file rollback are distinct; no general transaction guarantee was found. |

## Independent non-SET discriminator

The input is the **unchanged archived versioned MIPS package** from `471decca` (SHA in sources.json). Upstream's cache build creates a real `.note.nixos.ldcache`. On that exact cached output:

| Ordinary request | Upstream | Both current Lean binaries |
|---|---|---|
| `--remove-needed does-not-exist.so` | success, cached file unchanged | success, cached file unchanged |
| `--remove-needed libfoo.so` | success, libfoo removed and cache invalidated | refuses `cached foreign replacement requires cache policy`; existing 0640 destination sentinel unchanged |

On the original **uncached** input, all three remove libfoo successfully. `--build-resolution-cache` and removal plus cache construction succeed upstream but both Lean binaries refuse `ParseError.not64Bit`. All 18 command/editor combinations were repeated through the portable runner. Successful files were reopened with normal upstream `--print-needed`, `--print-rpath` and readelf. Source bytes were never used as output paths. The records include exact binary/input/output hashes and destination modes. No new build or whole-suite rerun occurred.

The removal request is ordered retained NEEDED rows minus the selected libfoo occurrence(s); invalidating a now-obsolete descriptor follows from that semantic change. It does not authorize destroying other NOTE payloads, index edges, version meanings or mapped owners. The absent-name request is an identity and must not acquire stronger invalidation prerequisites. These finite tests establish an actionable refusal boundary, **not** a proof of generic cache invalidation, cache-loader consumption, successful execution after deleting a required dependency, or whole upstream parity.

The responsible actual source is `StoredNeeded.noRuntimeCache` (named section plus independently mapped cache records) and `Flags.cachePublication`; standalone foreign removal reaches it after class-selected filtering. The typed `ResolutionCache.removeWithProgramMap` is not a generic class/endian writer. The existing [dedicated index-stable invalidation comparison](../../index-stable-cache/README.md) offers a source-licensed alternative, but currently has an explicit ELF64 little-endian profile and no generic NOTE re-election/useful-public proof. Verify that helper and its erased-reference guards before generalizing it; do not merely bypass source cache absence or port C++ mutation caches.

## Replay

```sh
python3 replay.py --repo REPO --selected SELECTED_NATIVE --joined JOINED_NATIVE \
  --cpp PINNED_UPSTREAM_NATIVE --out FRESH_OUTPUT
```

The runner extracts its original from the immutable Git fixture and invokes only ordinary process arguments. It preserves refusal sentinels and does not compile anything. [Historical feature contracts](../../../11-upstream-feature-contracts.md) distinguish proposed semantic obligations from implemented source profiles. The full goal remains open despite 145 passing selected-suite scripts and ten skips.

Removing a direct dependency and removing a version requirement are different requests. On the cached MIPS executable, upstream removes either or both NEEDED names in source order. Removing libc.so.6 leaves a VERNEED provider named libc.so.6 with three GLIBC version requirements even when the resulting NEEDED list is empty. Removing only an absent name gives the exact cached input bytes. The checked request therefore filters the ordered NEEDED list, invalidates the named cache on change and retains the independently declared version requirements on these inputs. A consumer requiring absence of every reference to libc.so.6 would need a different contract. Run the script from this repository with the pinned C++ editor path as its argument. [Reference replay](versioned-removal.py) · [Five observations](versioned-removal.jsonl).

The MIPS guest separates three outcomes of ordinary upstream removal. With the archived provider libraries installed and the stock guest glibc, the original executable, its cached copy, and removal of an absent name all return 46. Removing only the direct libc.so.6 entry also returns 46. Removing only libfoo.so reaches symbol lookup and fails on foo. Removing both leaves the preserved libc version requirements without a needed map and glibc fails during version checking. Both failures return 127, so the exit code alone does not distinguish them. The run sets a package-local library path explicitly. It exercises stock dynamic loading and makes no inference about Nix-specific cache lookup. To replay, append the authenticated qemu-mipsel-static path and the guest sysroot to the script arguments. [Guest outputs and distinct diagnostics](versioned-guests.jsonl) · [Original binary and guest hashes](../../foreign-official-mips-pages/version-filename-origin/results.json).


The first ordinary Lean file-handler candidate produced the following independent stock-glibc results from that same cached input. Upstream's reader and readelf re-elected the same retained version requirements in all four files. The three candidate files lost the named cache. Once a native candidate is available, pass its path via `--editor` to the guest replay; the initial cache and query oracle continue to come from upstream.

| Removed names | File SHA-256 prefix | Loader observation |
| --- | --- | --- |
| Original cache | e1cba0cb7309 | Returns 46 |
| libfoo.so | 2d186baf7f3f | Symbol lookup fails on foo, exit 127 |
| libc.so.6 | 87dcba3d1cfc | Returns 46 |
| Both | 9cfa03eb1241 | Version check fails, exit 127 |
