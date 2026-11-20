# Public NEEDED substitution and versioned provider controls

The candidate applies the same one-step substitution to the ordered runtime and section dependency names and to both interpretations of each GNU version-need filename. A grouped swap exchanges the names. Two successive invocations instead turn both names into the initial first name. A repeated request key takes its last value. The controls inspect both sets of names, the retained version requirements and the unknown-tag value directly in each file. The actual versioned executable runs successfully with the exchanged providers after the grouped swap. In the original provider directory the same bytes fail loader version checking. [Native fixture generator and dual reader](../needed-substitution/replay.py), [public flag controls](public_controls.py)

| Discriminator | Production c9cdcea, build 804efdfa | Production 87ac76c and upstream 2b4b49d |
| --- | --- | --- |
| Shared/split string pools, including independent runtime and section suffix references | Native run succeeds, both pairs of views decode correctly | Two split version-string cases lose a readable requested filename |
| Cross-linked DYNAMIC with incompatible requested views | Fails before writing the destination | Both report success without the two requested meanings |
| Overlapping version owner and auxiliary hash | Fails with explicit destination sentinel intact, input retained in-place | Both report success and change a retained hash |
| Version count zero with a live native linked chain | Refuses the inconsistent count, preserving destination | Both change the DYNAMIC name without changing the chain's owner |
| Two distinct newly allocated names | Both views acquire their requested names | Both comparators also succeed |

Candidate passed 20/20. Each comparator missed six controls, counting separate explicit-destination and in-place cases for the overlapping owner. The published receipts retain every executable digest, source/output digest, request and native status where run. The local map test also executes the divergent suffix and separate-allocation cases through the actual flag program. Only the indicated provider worlds were tested. [Candidate](candidate.json.gz), [baseline](parent.json.gz), [upstream](upstream.json.gz), [upstream replacement implementation](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2000-L2138)

## Cache note and consumer

On this version-free suffix-only path, the three editors retain the old note bytes. Its old key remains printable by inspecting the note. A second actual `--build-resolution-cache` fails because a note is already present. The recorded tools provide no `--print-resolution-cache` option. The ordinary versioned swap removes the note and zeroes its old payload. An unmatched substitution retains the complete original file. [Suffix control](suffix_cache.py), [candidate](candidate-suffix.json.gz), [baseline](parent-suffix.json.gz), [upstream](upstream-suffix.json.gz)

The proposed loader compares the requested library name against the table's keys and uses the first exact match. After an environment-path miss, an eligible RUNPATH permits the matching recorded candidate to run before ordinary RUNPATH search. An absent key falls through. The six tests used the actual patched AArch64 glibc 2.42 and immutable Nix store providers exporting different return values. [Proposed glibc cache patch at 77d4a63](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch#L144-L326), [loader build and prior controls](../../../denotation/cache/proposed-native-loader/README.md), [new control](cache_consumer.py)

| Input/request | Actual loaded computation | Cache evidence |
| --- | --- | --- |
| One source NEEDED, olddup.so | Returns 37 from the old provider | One exact hit |
| Its suffix edit to dup.so | Returns 91, same as editing the source without a note | No exact hit for new key, old key skipped |
| Source NEEDED olddup.so and dup.so | Returns 37 | Both keys hit |
| Same edit, now dup.so twice | Returns 91, same as editing the source without a note | One exact hit for the already-present new key, one loaded provider |

The stale note contains the full store pathname to the old provider. The store directory also remains in the original and edited RUNPATH, and the original dependency spelling can remain in .dynstr. Scrubbing the note alone would not establish removal of a Nix store reference. These observed cache misses and hits change the route to the provider without changing the requested new provider in these worlds. [Candidate loader records](candidate-cache.json.gz), [baseline loader records](parent-cache.json.gz)

## Replay

From this directory on a little-endian AArch64 glibc host with a native C compiler and GNU objcopy, set `PARENT` to the original production executable and `CANDIDATE` to the revision under test. Fixture generation uses the checked-in, hash-verified prior native-generator fragment. It requires no Lean research SDK. The optional proposed-loader controls additionally require Nix store insertion access and the patched loader with its matching libc build directory. The test registers a generated provider directory in the Nix store without a GC root.

```sh
work=$(mktemp -d)
python3 fixtures.py --out "$work/fixture" --seed-writer "$PARENT"
python3 public_controls.py --binary "$CANDIDATE" --fixture "$work/fixture" \
  --cache-seed "$work/fixture/cached" --out "$work/public" --enforce
python3 suffix_cache.py --tool "$CANDIDATE" --out "$work/suffix"
python3 cache_consumer.py --tool "$CANDIDATE" --loader "$PROPOSED_LD" \
  --libc-dir "$MATCHING_LIBC" --out "$work"
```

Omit `--enforce` when collecting a comparator with known failing edits. The binary hashes record the tested builds. The replay evaluates the bytes and native behavior of the executable supplied by the caller.

## Production integration and proof scope

The original production CLI is `87ac76c`. The shared metadata reader is `443348f` (same patch as `2411761`), the NEEDED migration is `c9cdcea`, and the joined NEEDED/VERDEF executable is `5318f528a7b2129a054d8ecabc9c42eb744eb044` (SHA-256 `bad32d0342284861a7c35d949e7344fe83d74368e92bed554865040e8ddd5cac`). The upstream source is `2b4b49d36b62690860414dd127f567be4f1f3208`.

[RequestedStored.lean](RequestedStored.lean) proves a source-only result for the normal request constructor and its byte-producing action together. On the admitted stored-string ELF64 little-endian profile, the original ordered dependency/provider observations, a real change in those observations and independently checked availability imply that `request` returns a request, its `apply` returns bytes, and interpreting those bytes gives the requested ordered names and the original decoded version requirements. Both observations use the same file reader. This theorem concerns the supplied source at the entry to those two functions. The flag runner can invalidate a cache, rerun the action on the resulting bytes and restore retained sections. It checks the actual result of these stages. Source-qualified success of this entire sequence, allocation for absent names, section-only edits and arbitrary filesystem output remain open. The legacy and normal callers both use the checked producer. The formerly unused parsed-file-only `CLI.replaceMany` and `replaceManyWithCache` wrappers were removed.

[Source cost by actual import root](source-cost.json) counts repository-owned Lean sources, including erased proofs. Against the shared metadata baseline the migration adds 514 physical lines and 435 nonblank lines to the public Main closure. The dedicated stored producer and its imports occupy 2,339 physical lines across five modules. The old NEEDED module imported 14,827 physical lines and the new NEEDED module imports 16,092. Other public callers already imported some of those dependencies. The combined NEEDED/VERDEF Main includes 23,438 physical lines across 74 modules, against 22,892 across 72 at the original production revision. The NEEDED change is an increase in verified behavior and code size. Research clients, tests, native support and SDK code are separate from the production Lean counts. Run `python3 source_cost.py REPO` to reproduce these figures.

The standalone NEEDED executable passed the four existing section-only cases for single/multiple entries using stored/new strings and four selected upstream cases (`replace-needed`, `replace-add-needed`, `build-resolution-cache-edits`, `repeated-updates`). [Three class/endianness controls](foreign.json) exercise the actual flag on the checked-in ppc64, i386 and s390 fixtures. The previous and combined Lean executables return identical early parser refusals, while upstream writes all three requested outputs. The original String-based arrival of POSIX arguments is also a limitation at this joint revision. A root control replaced the first byte of the old library name on an installed ELF with FF: an actual FF command-line operand matches under C, but arrives as replacement UTF-8 under this revision and leaves that source name unchanged.

Using the production Lean 4.29.1 SDK on PATH and this package's absolute directory in `PROOF_DIR`, run in the selected joint checkout:

```sh
cd lean
lake build
lake env lean -DwarningAsError=true "$PROOF_DIR/RequestedStored.lean"
lake env lean "$PROOF_DIR/NeededAxioms.lean"
```

The latter queried all 302 owned declarations in StoredNeeded (220), SectionNeeded (8) and NeededReplacement (74) in the compiled joint. Their reported axiom sets are subsets of `propext`, `Quot.sound` and `Classical.choice`.
