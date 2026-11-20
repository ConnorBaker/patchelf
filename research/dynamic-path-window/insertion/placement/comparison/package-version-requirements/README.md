# Package version requirements across ordinary RUNPATH placements

The observed value is an ordered list of providers. Each occurrence gives the filename bytes, revision and ordered auxiliary entries. Each auxiliary retains its name bytes, hash, flags and complete version index field. The implementation uses the existing `Versions.decode` and `NeedRecord.meaning`. Chain links, string offsets and placement describe how the reader obtains that value. [Executable declarations and their projections](../useful-public-insertion/README.md)

`PackageNeed.replay` derives successful decoding of the same records after any size-preserving or growing byte transformation with the stated frame. The computable sufficient source condition protects the 16 bytes of each reached Verneed and Vernaux header and each filename and auxiliary name from its referenced index through its first NUL. A source with the same bytes at an overlapping write can also preserve the observation. The guard conservatively requires disjointness. The theorem reuses the actual nested chain parser, its forward and termination checks, and the existing CString prefix theorem. There is no rewritten GNU version parser. [Need reader and source support](PackageNeed.lean) · [Traversal and byte-frame lemmas](VersionChainFrame.lean)

The role selector separately resolves the dynamic address and count, maps the table to its uniquely matching section and interprets the runtime and numerically section-linked string pools. This directory supplies the data law for each selected view. Its diagnostic calls the selector independently on each actual file. The complete package setter and its source-useful proof belong to the GNU version caller. These requirements preserve this file's local version assertions. Finding the dependency in the environment, matching a provider's definition, relocating, and handling every loader phase require further observations. glibc's version checker reads the dependency filename and the required version name, flags and hash while walking the linked records. [glibc 2.39 version dependency checking](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c) · [Diagnostic](NeedProfileMain.lean)

The replay uses a pinned arm64 apt and the ordinary writer preceding GNU requirement retention. Independent decoding checks six providers and eleven auxiliaries. It moves a copy of either the provider name or one auxiliary name so that its NUL lies at byte 3707, the first fresh-write byte. The stored policy preserves both names. The older fresh writer changes them. Moving the NUL one byte earlier admits the fresh write and preserves the complete observation. A separate source redirects only the version section's string-table link to a copied file-backed string table. Both source views agree. After the older fresh write, only the runtime view changes. These cases exercise the source condition against alternate representations of the same requirements. [Replay](replay.py)

The two proof modules compile on the pinned Lean 4.36.0-rc2 eager-15 parent. The diagnostic additionally imports `PackageVersionElection` at digest `7bec82e4ea30fd67318a61a2ab56d424a025b49e28ea04f11835434f5d510a28`. Using a checked project import directory containing these modules, run from this directory with absolute paths for the toolchain inputs.

```sh
python3 replay.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$IMPORTS" \
  --source NeedProfileMain.lean --eager ../eager-versym-retention/EagerRunpathMain.lean \
  --out "$SCRATCH"
```

## Public ordinary package caller

`PackageVersionMain` invokes the stored/fresh shared writer with the elected GNU requirement and definition profile. Its `ready` mode constructs the actual source witness used by the useful-success theorem, without running the writer. Its `compare` mode reads both files and compares every field in the complete paired runtime and section-linked version meanings. Its `read` mode prints summary rows. The precise source checker is the existing eager checker generalized over the extra source footprint predicate. The previous eager instance agrees by definitional equality on every source, request and branch. [CLI](PackageVersionMain.lean) · [Parametric source checker](QualifyRunpath.lean) · [All-input eager specialization](QualifyEagerExact.lean)

The matched controls invoke the actual checker and setter with relative filenames containing spaces. They check positive stored/fresh unmodified apt, stored alternatives on the provider and auxiliary aliases, fresh refusal with a preexisting destination sentinel, and admitted fresh placement one byte beyond the auxiliary terminator. The split-pool source satisfies both stored GNU footprint checks but fails the older stored constructor’s section-role preflight. For the shorter already-stored request `libc.so.6`, fresh placement starts after the alias NUL and the public chooser takes that branch. The longer fresh request still refuses. The first public harness expected a stored witness here and failed. The correction keeps both source conditions visible. The installed libz reader case additionally checks a VERDEF entry with a parent auxiliary. [Public replay](public-cases.py) · [Lower reader controls](need-controls.json)

```sh
python3 public-cases.py --lake "$LAKE" --mathlib "$MATHLIB" --imports "$IMPORTS" \
  --source PackageVersionMain.lean --out "$SCRATCH"
```

The public effect retains the pair even when the input views already disagree. In the additional split-pool source, version index 7 names GLIBC_2.34 in the runtime pool and GLIBC_2.35 in the linked pool. The source qualifies for fresh placement, and independent reads of the output return the same two names. String/hash consistency, agreement of the two views, and satisfaction by installed providers are distinct source properties. [Executable distinction](divergent.py) · [Matched ordinary caller outcomes](public-controls.json)
