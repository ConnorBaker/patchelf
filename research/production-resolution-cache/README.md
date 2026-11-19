# Production resolution-cache parity checkpoint (2026-11-19)

This track implements upstream's **persistent** `.note.nixos.ldcache` feature in
production. C++ mutable implementation caches are not an architectural requirement.
The reference is official patchelf master
`2b4b49d36b62690860414dd127f567be4f1f3208`, `src/patchelf.cc` blob
`1e55df093aa8b289fe3c44417b3ac141547105be`: note construction/search at
2281–2587, cache removal at 2310–2370, and symbol index transport in
`rewriteHeaders` around 1490. These are finite executable parity changes, not a
formal ELF realization theorem or a concision acceptance result.

## Actual behavior and consumers

`lean/Patchelf/Elf/ResolutionCacheIO.lean` reads the selected last RUNPATH, or
last RPATH if RUNPATH is absent, and ordered DT_NEEDED occurrences up to DT_NULL.
The resolver retains path and dependency duplicates, includes trailing empty path
components, skips dependencies containing `/`, sorts descriptor keys, and uses
real POSIX `access(2)`. Relative/empty/token paths and inaccessible or hwcaps
search directories produce hints. Exact candidates need readable files; this
feature does not inspect candidate ELF machine identity. Existing bounded note
descriptors are compared for idempotence; a different or unreadable descriptor
fails before publishing output. Missing path/dependencies/resolutions warn and
leave an uncached input unchanged; the same situations with an existing note fail
as stale. No native loader equivalence follows merely from those comparisons.

`ResolutionCache.lean` appends a read-only LOAD containing the relocated PHT and
note. It sets PT_PHDR coherently using the original first-LOAD bias, preserves
existing file payloads, moves the nonallocated name table, and appends the note
section and SHT. Removal scrubs the old note bytes, removes matching cache LOAD
and NOTE occurrences, compacts raw PHT/SHT rows, updates section links and
relocation target indices, and transports **both static and dynamic symbol**
section indices. Raw copying preserves otherwise-unparsed fields and physical
DYNAMIC slots after DT_NULL.

`CLI/Flags.lean` stages invalidation before the relevant mutation and reparses
cleaned bytes. Path no-ops and tag-only conversion retain cache; actual path
changes, path removal, absent-path shrink, matching needed removal/addition and
non-suffix replacement drop it. A changed version-need filename invalidates even
when a DT_NEEDED suffix change alone would retain cache. `NeededReplacement.lean`
resolves every request against original linked pools and performs simultaneous
replacement, including version-only matches and distinct version string pools.
Legacy subcommands use that same planner. Legacy's existing-string reuse policy
is retained explicitly (`plan ... true`), while upstream flags retain the upstream
allocation policy. This does not change invalidation events.

The flag integration transports elected program occurrence identities across
cache header edits rather than searching again by equal names or ranges. The
later observer remedy `e46b13f` additionally carries one elected set of source
byte observations through subsequent NEEDED edits; that independent commit is
not included in this checkpoint's `9bed58f` source.

## Explicit supported profile and remaining coverage

Production cache parsing/construction is ELF64 little endian, with UTF-8 path and
dependency text. Realization requires a LOAD, a nonnegative page-aligned first
LOAD bias, power-of-two page size at least four, at most one PT_PHDR, ordinary ELF
header counts, a nonallocated section-name table, word fit and at most 64 MiB
padding. These are supported-profile/realization restrictions, not general ELF
validity. This producer remains separate from the bounded AArch64 research
Path/Needed proof and its actual useful-source theorem.

Cache removal rejects affected SHT_GROUP membership or SHT_SYMTAB_SHNDX payload
references until their transport is implemented. Unaffected payloads survive,
and the first GROUP word is flags. The guard is a supported-profile restriction;
it does not establish universal hidden-consumer safety. In particular, debug,
processor-specific, unknown raw section consumers and arbitrary malicious aliases
have no complete preservation theorem. The four guard controls construct bounded
raw consumer words; they are not native-loader evidence for GROUP-bearing files.

## Verification scope

The production SDK is Lean 4.29.1, with a system C compiler for the nine-line
POSIX shim. Production builds were strict successful Lake builds after removing
the complete affected project source-reverse artifact closure from an established
consistent parent; immediate object identity was not used as the reuse rule.

Checked-in portable controls:

* `lean/tests/cases/59-cli-resolution-cache.sh`: 42 differential CLI construction,
  descriptor, idempotence, stale rejection, invalidation, scrubbing and static
  SECTION-symbol ownership comparisons when the native reference is supplied.
* `60-cli-cache-legacy.sh`: 11 legacy invalidation/source-immutability controls.
* `61-cli-cache-index-guards.sh`: four affected/unaffected GROUP/SHNDX controls.
* Original `10-cli-replace-needed-reuse.sh` remains unchanged and passes: the
  legacy existing-string and file-size behavior was preserved.

Run from a clean checkout with the pinned SDK on PATH:

```sh
cd lean
lake build patchelf
PATCHELF_C_BIN=/path/to/pinned/upstream/patchelf sh tests/run.sh
```

The six official `build-resolution-cache*.sh` scripts also passed on the joint
class/placement executable `ac868e5` plus `078af18` (SHA-256 recorded in the
manifest). They use actual native PIE, non-PIE and SECTION-symbol fixtures and
execute the emitted programs. That executable includes independent mapped-dynstr
growth fixes, and is not falsely identified as this checkpoint's exact binary.
Earlier exact `752f40f` ran four of six successfully; its two LOAD-coverage
failures remain recorded. A first placement fix reached five of six; the remaining
flag-needed direct encode bypass was separately corrected before all six passed.
The exact `9bed58f` production controller passed 63 cases, failed zero and skipped
two (unsupported fixture/profile cases). The result and exact selected sources are recorded in
`evidence.json`; later root integration must be rebuilt and tested independently.

No source reduction is claimed. The manifest generates exact physical/nonblank
counts for selected new runtime/build/test files only; this is not a whole import,
proof or production retirement accounting.
