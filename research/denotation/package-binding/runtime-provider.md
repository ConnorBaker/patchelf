# Which version of a GNU export can another file call?

On the original AArch64 provider, glibc resolves `api@V1` in a requester’s JUMP_SLOT, and the call returns 35. The equivalent disjoint provider keeps the version halfword in its named section. The aliased provider puts the runtime halfword in its original RPATH tag. The previous provider reader rejected the alias because the symbol **editor** required the two backing addresses to coincide. This lost a working original, its working forced-RPATH output, and the ability to explain the broken default SET output. It accepted the disjoint input and a supplied repair. [Original package construction](../../production-cli-parity/runtime-path-stop/version-symbol-association/export-reader.py) · [Editor’s source condition](../../../editor/Editor/Dynamic.lean#L1040-L1069)

| Provider | Runtime key of api | Default / explicit V1 / explicit V2 | External requester |
|---|---:|---|---|
| Original alias or disjoint original | 15 | 35 / 35 / missing | 35 |
| Default SET, disjoint source | 15 | 35 / 35 / missing | 35 |
| Historical default SET, alias | 29 | 35 / missing / 35 | Missing api@V1 |
| Forced SET on alias, or repaired default output | 15 | 35 / 35 / missing | 35 |

The executable provider model now takes each watched halfword from `DT_VERSYM + 2 × ordinal`, in the same original 4 KiB loaded mapping as the requester. It reads VERDEF headers, names and hashes from the mapped addresses the active DYNAMIC row supplies. The same version key can select a different declaration in another object. The old editor property that the named version table supplies those bytes has no role in this lookup. The caller still needs the raw high bit for unversioned lookup, including the distinction between a legacy reference and a default query. The six existing query-order controls and both original JUMP_SLOT observations in the symbol-rename package still pass. [Shared version word](ElfInput.lean) · [Provider reading and winner](GnuProvider.lean) · [glibc lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L93-L157)

The supported provider profile is little-endian AArch64 ELF64 with an eligible 4 KiB mapping. It requires a unique active PT_DYNAMIC, backed ranges through a unique nominal LOAD with readable effective pages, and single DYNAMIC roots for its used tables. Unique DYNSYM and GNU hash sections supply the matched runtime extents, and the hash section links to the elected symbol table. The GNU hash must pass the existing table reconstruction check and have a nonempty indexed suffix. Watched definitions must be ordinary, nonzero, strong global functions of default visibility in nonreserved sections. Explicit named versions require a unique low index of at least two and a valid primary VERDEF name and hash. The existing per-object winner handles the supported legacy and default queries. Other ELF architectures, scopes and kinds of exported values remain outside this file reader. [Wire hash interpretation](../../../editor/Editor/SymbolHash.lean) · [Actual source conditions](GnuProvider.lean)

Setting RUNPATH changes the path used to open a provider. A specification should interpret the original version requirement in the **requested search environment**. Even a correct edit can select a different object and return a different value. On the scoped package, changing the search mode moves the call from provider 31 to 79. The two-original version-index replay holds the providers fixed to isolate changes to local version keys. A subscriber to the Vernaux byte then selects table rebinding, and a subscriber to the pointer byte selects coherent key renumbering. The latter changes the declaration bytes the selected rebinding route promises to retain. [Search-mode package](../../../theory/tests/cached_retag.py) · [Two original byte readers](version-index.md) · [Selected rebinding guarantee](../../../theory/ElfTheory/FirstPath.lean#L326-L338)

The requester’s address reader uses 4 KiB pages. The selected editor also preserves the version words in its other admitted page mappings. There is a further limit in the GNU lookup model: the reader masks the upper bit of the **requirement's** `vna_other`. On glibc 2.39 that bit becomes the request's hidden flag. For a versioned provider whose candidate has zero version hash and a clear hidden bit, the flag matters when its version fails the requested match. The provider model covers explicitly named strong functions. This fallback boundary follows from the source. The existing native hidden-bit control varies the symbol’s VERSYM word. [Requester and search input](ElfInput.lean#L34-L74) · [Provider selection](GnuProvider.lean#L19-L30) · [glibc request construction](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L270-L290) · [glibc lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L86-L113)

Relative to `71bf39618`, the closed first-party Lean source graph reached by `GnuProvider.lean` falls from 18 modules, 4,195 lines and 225,823 bytes to 17 modules, 4,121 lines and 222,224 bytes. Count each reachable local `Editor.*` module, `FiniteNeed`, `PackageBinding`, `ElfInput` and `GnuProvider` once. The provider and requester sources together add 12 lines. Removing the provider's dependency on the 86-line `Editor.SymbolRename` accounts for the 74-line net reduction. The public name editor still uses that module. No new production writer or Mathlib dependency is charged to this change.

With the historical selected executable as its optional argument, the existing research command runs the unchanged query corpus, compiles the actual reader, and observes the ordinary alias/disjoint edits. The native client runs both lazy and immediate calls and compares the resolved GOT value at the readelf-elected relocation destination against `dlvsym`. The changed alias loses V1 at first binding. Clearing only the GNU bloom words in a private copy makes both native lookup and the model reject `api`. The 64-digit historical binary hash is recorded in the requester comparison. [Command driver](raw-symbols.py) · [Linked original and ordinary invocation](../../production-cli-parity/runtime-path-stop/version-symbol-association/export-reader.py) · [Historical executable](version-index.md)

```sh
python3 -B research/denotation/package-binding/raw-symbols.py /path/to/historical/patchelf-theory
```


## Which provider should a path edit select?

For a direct slash-free NEEDED in a supplied glibc namespace, the original loaded DSO determines the embedded search order. The last active RUNPATH wins, including an empty one. Without RUNPATH the reader takes the last RPATH, or an empty directory list when no RPATH exists. A resident alias wins before a disk probe. On a miss the two orders are

| Original requester | Order after a resident miss |
|---|---|
| RUNPATH present | Effective environment, requester RUNPATH, eligible cache and default probes |
| RUNPATH absent | Requester RPATH, inherited RPATHs in loader order, effective environment, eligible cache and default probes |

Empty RUNPATH suppresses the inherited directories even though its own list has no entries. A dormant RPATH operand need never identify a valid string to derive this search. `ElfInput.dependencies` and `readSlots` acquire the same tagged path. `interpret` and its source certificate `Available.files` use the same `DirectPath.order` to perform and certify the first successful probe. The certificate still requires the earlier misses, startup version checks and symbol definitions in the consulted scope. [Directory and availability equations](../PackageBinding.lean) · [Original tag election](ElfInput.lean) · [GNU tag acquisition](https://github.com/bminor/glibc/blob/glibc-2.39/elf/get-dynamic-info.h#L42-L64) · [GNU search phases](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1888-L1949) · [Empty-path handling](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L578-L611)

The direct versioned requester in the two-slot replay originally places the VERSYM key for `api@VERS_1` in its RPATH tag. Both selected SET modes print the original path. The acquired imports, strong requirements and NEEDED identities agree with the requested edit on the published files. On the two original GOT addresses these are the resulting calls to `anchor` and `api`. Each observation used a fresh process, called both functions under lazy and immediate binding, and compared both resolved addresses and defining file identities with the Lean GNU provider reader.

| Effective search world | Original RPATH `old` | Default SET to `new` | Forced SET to `new` |
|---|---:|---:|---:|
| Clean | 61, 35 | 71, 45 | 71, 45 |
| Competing LD_LIBRARY_PATH | 61, 35 | 81, 55 | 71, 45 |
| Competing directory and resident `new` SONAME | 71, 45 | 71, 45 | 71, 45 |

The world must identify ancestor directories in the order glibc visits the loader chain and main, interpret token expansion against each supplying object, and supply eligible environment, cache/default hits and symbol scope for the observed process. This experiment uses a fixed ordinary nonsecure process, slash-free dependency names with no dynamic tokens, valid candidates and explicit strong versions. It does not derive the filesystem, audit policy, dependencies of ancestors, or the requirement’s hidden-bit fallback. `DirectPath.order` describes ordinary direct acquisition in this supplied world. It does not imply that all page-size worlds bind to the same version. [Native and file replay](path-search.py) · [GNU resident election](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1819-L1856) · [GNU cache and default policy](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1943-L2044)

Against `329904b57`, the first-party source closure of the research requester and its availability proof grows from 3,995 to 4,007 lines. Including the actual GNU provider reader gives 17 modules, 4,121 to 4,133 lines (222,224 to 222,842 bytes). The public editor stays at 8,229 maintained lines. The additional twelve research lines carry the observed mode and the ancestry input. No dependency was added. The previous main-executable role/phase experiment replays its pinned reader and proof. [Historical comparison](../first-runpath/joint/role-meaning/README.md)

```sh
python3 -B research/denotation/package-binding/path-search.py theory/.lake/build/bin/patchelf-theory
```

## A single DSO can import and export versions

A GNU-linked AArch64 wrapper calls `leaf@DEP` at its mapped JUMP_SLOT and publishes `api@@PUB` to an independently linked PLT caller. On the original, the wrapper's local indices are 15 for DEP and 29 for PUB. On this source the ordinary selected SET from RPATH to RUNPATH can keep both numbers. It prints the original path and the external call returns 35 after SET. The following alternatives test the proposed transposition on **that same public SET output**. In every transposed row the requester's imported VERSYM and Vernaux both use 29. [Reproducer](mixed-version.py) · [Requester join theorem](VersionTransport.lean)

| Additional assignments after SET | Unversioned wrapper call | Explicit `api@PUB` / `api@DEP` | Independent caller of `api@PUB` |
|---|---:|---|---|
| Retain original numbering, or transpose all affected keys | 35 | 35 / missing | 35 |
| Transpose the PUB definition but omit `api`'s exported VERSYM | 35 | missing / 35 | Undefined symbol `api, version PUB` |
| Transpose every affected VERSYM but omit the PUB definition’s `vd_ndx` | `leaf, version PUB` fails | Process fails at import binding | Import already fails |

For the collision in the last row glibc fills one object-local table first from Vernaux, then from non-base Verdef. The latter overwrites the name and hash at key 29. Both input streams agree with the narrowed VERSYM-to-Vernaux join while the loader calls for the wrong version. For the middle row glibc uses the exported ordinal's unchanged 29 to obtain DEP. The originally absent lookup becomes available. With the two version arrays at different file offsets, correcting the entire declared array at 0x2ac still leaves that external failure when the active four-word array at 0x378 contains the stale exported index. GNU readelf displays DEP at the final ordinal and both native binding modes reproduce the result. [glibc version table construction](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L294-L351) · [glibc exported-symbol check](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L86-L112)

The sufficient equation on this profile is `newTable[e(k)] = oldTable[k]` for each reached version payload, paired with `newKey(ordinal) = e(oldKey(ordinal))` for each elected import **and export**. Payload includes the name, hash, owner and applicable flags. Explicit negative lookups matter. A constructor can use an import-only rule on a domain where the changed keys have no independently interpreted definitions or exported uses. This example does not require every DSO with VERDEF to refuse. It exercises explicit strong definitions and a tested default lookup on one host, without claiming a full GNU lookup theorem. The ordinary editor contains no code from this control.

```sh
python3 -B research/denotation/package-binding/mixed-version.py theory/.lake/build/bin/patchelf-theory
```

## When may an unversioned definition fill an explicitly versioned relocation?

At a requester's relocation ordinal, VERSYM supplies the low 15-bit key. The corresponding Vernaux supplies the name, hash, owner and a separate hidden flag in bit 15 of `vna_other`. For the GNU provider domain below, an exact name and hash match wins. An ordinary unversioned definition can also win when the request is visible, the candidate version entry has zero hash, and the candidate's own VERSYM hidden bit is clear. This is observable even when the named dependency supplies every requested version marker. The glibc `dlvsym` interface sets the request hidden flag. [glibc requester slot construction](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-version.c#L306-L313) · [Candidate comparison](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L99-L122) · [Explicit-version API](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-sym.c#L165-L183)

The research interpreter carries that bit on `Import`. The scope visits each defining object with the same import. The GNU provider follows its hash-qualified rows in order using Lean's `List.find?`. A provider symbol at the reserved global version slot 1 contributes an unversioned candidate. The admitted profile uses strong, default-visible, section-defined functions in an ELF64 GNU-only provider with valid VERSYM and VERDEF, a global version slot with zero hash, and validated nonzero hashes for named definitions. Providers with no version tables and arbitrary weak, TLS or IFUNC resolution lie outside the reader. The startup version check still consults the named object's advertised versions. The checked selection equation on previously accepted, entirely named rosters recovers exact-only lookup for either request bit. [Requester reading](ElfInput.lean) · [Scope and correspondence](../PackageBinding.lean) · [Provider reading](GnuProvider.lean) · [Compatibility proof and executable interpretation](VernauxFallback.lean)

| Provider available for `api@VERS_1` | Visible request | Hidden request |
|---|---|---|
| Named dependency with both exact definitions | 35, named object | 35, named object |
| Earlier object with plain `api` and real VERS_1 marker, then exact named dependency | 73, earlier object | 35, named object |
| Named dependency with plain `api` and real VERS_1 marker | 73, named object | Missing `api@VERS_1` |

Each file has two JUMP_SLOTs. The other call, `anchor@VERS_1`, returns 61. In the last hidden case eager binding fails at load and lazy binding succeeds through the call to `anchor` before failing at `api`. For each success the replay compares the package interpretation's named object, defining object and object-relative function value with the resident dependency and the two actual GOT target offsets. It runs fresh processes on each of the two original RPATH files, on the ordinary SET outputs, and on those outputs after independently transposing local key 15 to 29 in both VERSYM consumers and the Vernaux producer. At each key the two inputs differ by byte 799 alone. The SET output hashes begin `2eac9893` and `53396fbc`; the exchanged outputs begin `b033bdf7` and `76df603e`. The transport obligation is to carry the original high bit with the reached version payload at its new key. Checking only the exact provider in the first row would accept losing it. [Native guest and file construction](vernaux-hidden.py) · [Original-key transport](VersionTransport.lean)

From `eae52ae8c`, the complete research reader/proof import closure rooted at `GnuProvider` is 17 project files, 4,133 → 4,138 lines and 222,952 → 223,106 bytes. Including its external Batteries source gives 4,299 → 4,304 lines and 229,866 → 230,020 bytes. Five other tracked proof/reader adapters (`Read.lean`, `controls.lean.inc`, `compare.py`, `path-search.py`, `symbol-rename.py`) have the same total line count and add 23 bytes in aggregate. The two new witness files add 167 lines and 8,711 bytes. This is a research interpretation measurement. The ordinary editor has no source change in this comparison. Earlier GNU explicit, dlsym and legacy row checks, paired rename and direct RUNPATH/RPATH search cases were rerun with their existing callers. [Raw GNU modes](raw-symbols.py) · [Paired rename](symbol-rename.py) · [Path lookup](path-search.py)

```sh
python3 -B research/denotation/package-binding/vernaux-hidden.py theory/.lake/build/bin/patchelf-theory
```
