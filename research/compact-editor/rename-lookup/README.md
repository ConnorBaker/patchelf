# Can a GNU symbol rename keep every dynamic-symbol ordinal?

On a versioned GNU library, one GNU hash bucket suffices to rename both versions of `vapi` to the fresh name `zzzz` while preserving every dynamic-symbol, version and relocation row. GNU libc needs the matching hash and name, the selected version and an eligible binding. It can obtain these from the original ordinal order. The experiment used a NUL-terminated four-byte spelling shared only by the two requested rows. It used the existing GNU hash section, kept its bloom dimensions, filled the membership bits from the new names, set the sole bucket to the first hashed ordinal and marked just the last chain word terminal. The new logical section is smaller. Pinned upstream retains the bucket count, groups rows by bucket, permutes the corresponding version rows and rewrites relocation symbol numbers. [Actual glibc lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L377-L409) · [Version selection](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L86-L154) · [Upstream implementation](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2604-L2711) · [Construction and fixture](replay.py)

The native consumer opens each file in its own process with `RTLD_NOW`. It calls `dlsym`, both explicit `dlvsym` versions, and the function pointer that the loader writes through the library's symbol-bearing relocation. It also obtains the active symbol and string tables from `dlinfo(RTLD_DI_LINKMAP)` and reads the name at the original default version's ordinal, 28. On AArch64 this relocation is `R_AARCH64_ABS64`. GNU libc was 2.39 and GNU bfd was 2.42. [Consumer](../../../editor/tests/rename_lookup.c) · [Versioned source and assertions](replay.py)

| Request and implementation | Default | V1 | V2 | Relocated call | Active name at original ordinal 28 |
| --- | ---: | ---: | ---: | ---: | --- |
| Original `vapi` | 22 | 11 | 22 | 22 | `vapi` |
| Fresh `zzzz`, one bucket | 22 | 11 | 22 | 22 | `zzzz` |
| Fresh `zzzz`, upstream | 22 | 11 | 22 | 22 | `padding_export_21` |
| Existing `padding_export_10`, one bucket | absent | 11 | 10 | 10 | `padding_export_10` |
| Existing `padding_export_10`, upstream | absent | 11 | 22 | 22 | `padding_export_32` |

The existing-name request redirects both old name offsets to the stored spelling. It creates two eligible default V2 definitions with different return values. On the one-bucket output, V2 first matches ordinal 25, which returns 10, while the relocation still names ordinal 28. On upstream's result the V2 implementation returning 22 precedes the implementation returning 10. Both outputs remove the old name. Preserving all stored ordinal references therefore suffices for some requests and changes program behavior on others. Even on the fresh-name output an observer that follows a stored ordinal distinguishes the two realizations. The compact command must choose what it promises on an ambiguous lookup. [Paired replay and four actual calls](replay.py)

**Work bound.** After a positive bloom test, one bucket permits up to one chain-word test per hashed ordinal. On the host's real libstdc++.so.6.0.33 the same `dlsym("_ZNSt11range_errorD1Ev")` returned the address of ordinal 6282 in both a reference and a one-bucket copy. The original 2,044 buckets put the first candidate 4 words from this hit. The single chain requires 6,074 word tests. These counts come from the actual bucket starts and confirmed hit, independent of wall-clock timing. Keeping the original bloom dimensions does not speed up successful chain traversal. [Replay](replay.py) · [Lookup loop](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L377-L409)

**Design consequence.** Treat the public map as simultaneous substitution on each source symbol, then specify ordered, version-qualified lookup and relocation outcomes. Prefer retaining an existing bucket partition when the renamed rows still form one contiguous run per bucket. A canonical one-bucket realization admits any ordinal order at the above cost. A useful first source condition is a fresh target with the same ordered eligible definitions and a coherent runtime and section-linked symbol/hash view. Allocation for longer names, independent string subscribers, SysV hash clients and divergent runtime tables remain separate obligations. The previous Lean model already proves ordered matches for the canonical one-bucket GNU table for all queries and eligibility predicates. Its query result is a list of matching ordinals and its bloom reader is ELF64. Applying full glibc version/default selection and proving the compact command publishes the required bytes are additional work. A finite map is suitable for request text. The ordered match list is needed where colliding versions can return different definitions. [Existing executable lookup](../../../lean/Patchelf/Elf/SymbolLookup.lean) · [Source-to-matches theorem](../../denotation/name-only/NameOnlyGNULookup.lean) · [Previously demonstrated split hash roles](../../production-cli-parity/runtime-path-stop/compound-rename/separate-hash/README.md)

Run `python3 replay.py` on the tested GNU AArch64 ELF64 little-endian toolchain, or pass the absolute pinned upstream binary as its single argument. The default builds that binary from Git and removes the temporary tree on exit. The executable itself never imports this experiment. Physical ordinals, bucket counts and winners for ambiguous duplicates can differ on other GNU toolchains.

## What does the upstream 2,000-symbol package require?

The pinned test generates a shared library defining `f1` through `f2000` and a main executable that calls each. It compares names and relocation listings before and after renaming and reversal. It then applies the definition map to both files and runs the pair with eager binding. The broader Lean editor and pinned upstream passed the actual script on AArch64. The selected theory executable refused the first rename invocation. Run `python3 -B official-lookup.py` in this directory with the broader native built. The replay builds the pinned editor and fixture from Git and removes its temporary directory. [Official test and fixture](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/rename-dynamic-symbols.sh) · [Replay](official-lookup.py)

| Provider or requester coordinate for f1 | Original | Broader Lean | Upstream |
|---|---:|---:|---:|
| Provider symbol ordinal | 104 | 104 | 1,057 |
| Provider name index | 85 | 12,962 | 12,962 |
| Provider GNU hash buckets | 1,031 | 1 | 1,031 |
| Requester JUMP_SLOT symbol ordinal | 1,078 | 1,078 | 1,078 |
| Requester name index | 614 | 32,933 | 32,933 |

Both renamed providers retained the definition value 74,376 and satisfied the renamed main. Upstream moved 1,999 of the 2,000 export ordinals. The broader editor retained all of them. The provider has no symbol-bearing relocation to any of those definitions in this fixture. The requester's JUMP_SLOT uses its own symbol ordinal. Restoring only the original GNU hash section on the broader output retained every renamed symbol and its ordinal. `nm -D` still listed `f1_special_suffix`; glibc found neither name for f1 and the eager client exited 127 on unresolved `f1929_special_suffix`. [Exact hash mutation and native check](official-lookup.py) · [Versioned definition and relocation controls](replay.py)

The new export names are pairwise suffix-incomparable. Each requires its own terminated bytes, for a combined lower bound of 40,893. Original dynamic pools had 10,978 bytes in the provider and 11,050 in the main. Both editors increased each by 40,893. A bounded spelling assignment can express the `st_name` part on a sufficiently large pool. The selected symbol reader already uses the standalone GNU and SysV hash module to validate the original index. A complete rename must also supply a coherent index on the final names and sufficient backing, preserve version and descriptor consumers, and select a winner for colliding lookups. The earlier versioned case above shows why those last conditions matter. This comparison established no source reduction for the selected SET or REPLACE operations. [Selected pool and symbol readings](../../../theory/ElfTheory/PoolUses.lean) · [Shared hash code](../../../editor/Editor/SymbolHash.lean) · [Broader rename construction](../../../editor/Editor/SymbolRename.lean)

## When can an original versioned lookup survive a rename with no hash writes?

A linked requester imports both `vAb@V1` and `vAb@@V2`. Its GNU-only provider puts the default V2 definition at ordinal 41, returning 22, and V1 at 42, returning 11. Both `st_name` words hold 344. The unrelated SONAME `libprovider-vBA` already supplies the target `vBA` at index 360. The two symbol spellings have equal 32-bit GNU hashes. For any format and raw table whose first hashed ordinal can be read, equal roster lengths and equal hash values from that ordinal onward give equal results from the actual `SymbolHash.observe` GNU reader, including errors. The proof unfolds its original read and rewrites the hash suffix by equality. The requester’s first hashed ordinal is 3, both renamed imports precede it at ordinals 1 and 2, and its hash reading survives the unrelated replacement `zzzz` as well. The provider’s first hashed ordinal is 1. It covers this file-local index reading. The running observation also needs the symbol descriptors, version words, provider and relocation sites. [Kernel-checked source law](unchanged-index/GnuHash.lean.inc) · [Original hash implementation](../../../editor/Editor/SymbolHash.lean#L36)

| Original provider grant | Original index 344 | C string at its original address | Ordinary broader rename | Occurrence inverse |
|---|---:|---|---|---|
| Low byte of first `st_name` at VA 0x738 | 344 | `vBA` | Refuses | Reuses old string storage |
| Four bytes of original spelling at VA 0x8d8 | 360 | `vAb` | Succeeds | Rebinds both operands |
| Both grants | — | — | Refuses | Refuses in the licensed window |

Each grant is a one- or four-byte static ELF object on the **original** file. The occurrence solver reads the two operands, the original version and hash owners and the other name observations. It admits changes inside the old four-byte wire and in the matching `st_name` words, subject to originally enrolled object and relocation grants. The low byte permits only indices 88 and 344 in this 370-byte pool. They originally spell `a_9` and `vAb`. Holding the old wire as well rules both out, while the otherwise suitable resident index 360 changes the held low byte. Moving the single-byte object to 0x73b admits the ordinary rebind. Both successful occurrence outputs have default/V1/V2 results 22/11/22 and the relocated requester returns 2211. Swapping only the two version halfwords, while holding both names, descriptors, indexes and machine code fixed, yields 11/22/11 and 1122. On the qualified 344 output, ordinary selected SET followed by REPLACE relocates the provider to `p/vBA` and retains 2211; withdrawal prevents loading. [Original resource solver](unchanged-index/OccurrenceRename.lean) · [Version and original-address observers](unchanged-index/replay.py)

The same root calculation compares every actually elected hash table. The equal-GNU-hash target fails the original SysV table on a SysV-only provider, and bypassing that check gives a missing versioned symbol. With both hash tables present, glibc uses the coherent GNU index and runs while the SysV observation still fails. A different resident target, `zzzz`, preserves the GNU requester's original hash reading but fails on the GNU provider. These cases distinguish the object, its role and its consumers. Neither resident constructor changes a bucket or provides new string storage. The 2,000-symbol upstream test above requires both. [Direct rebind and deliberate bypass](unchanged-index/ResidentLookup.lean) · [Official fixture](official-lookup.py)

The selected editor already links `Editor.SymbolHash`. Relative to its compiled import manifests, importing `Editor.Dynamic` for `symbolOwners`, `symbolRows` and `writeSymbolTables` adds 1,787 lines (104,782 bytes); adding `SymbolRename` brings the increase to 1,873 (109,222 bytes). The 47-line occurrence experiment still uses those broader owner and storage readers. Its final test compares the fresh complete public reading. The proof covers the GNU component on every admitted hash suffix; the package-level binding and raw-byte claims here are measured on these inputs. The broader command separately checks competing default/version definitions before publishing a changing map. It adds a real qualifying original beyond the broader command, retires zero production modules and exposes no new selected CLI action. The scoped Lean readers, original hash proof and package checker can be replayed from the repository root on AArch64 GNU/Linux with the selected and broader commands built and the pinned Lean toolchain on PATH: `python3 -B research/compact-editor/rename-lookup/unchanged-index/replay.py`. [Selected symbol enrollment](../../../theory/ElfTheory/PoolUses.lean#L44) · [Broader symbol ownership](../../../editor/Editor/Dynamic.lean#L1040) · [Broader rename](../../../editor/Editor/SymbolRename.lean#L53)

## Can disjoint versions authorize merging two occupied names?

On native AArch64 glibc 2.39 the GNU-only provider offers `vAb@V1` (ordinal 41, version word 0x8002, value 11) and `vBA@@V2` (ordinal 42, version word 3, value 22). For `vAb → vBA`, the ordinary broader command accepts the requester and refuses the provider. The direct rebind writes the resident index into the old symbol's four-byte name operand. It leaves the GNU hash table intact and satisfies the exact `SymbolRename.renamed` reading for both files. The relocated versioned requester's two calls still return 11 and 22. The existing V2 lookup and the default `dlsym(vBA)` return 22 on both providers. The merged provider also answers `dlvsym(vBA,V1)` with 11. [Direct realization](unchanged-index/ResidentLookup.lean) · [Native replay](unchanged-index/replay.py)

An unchanged requester with a versionless `JUMP_SLOT(vBA)` returns 22 before and 11 after, under both lazy and eager binding. The original versionless `JUMP_SLOT(vAb)` returns 11. After translating both requests to the same name they require 22 and 11 from the same scope. A single winner cannot preserve both original successes. glibc accepts the early hidden version at index 2 for a legacy relocation, whereas `DL_LOOKUP_RETURN_NEWEST` gives `dlsym` a different eligibility rule. Explicit version names alone would also miss the two competing V2 definitions in the earlier `padding_export_10` example. [glibc version test](../../denotation/typed-relocations/references/glibc-2.40-dl-lookup.c#L124) · [Earlier conflicting V2 definitions](replay.py)

The current 17-line `separated` scans the symbol roster once using two hash maps. It registers different source spellings before inspecting STB_LOCAL and hidden/internal visibility, so that veto also covers definitions outside public lookup. Its version check considers only changed definitions. Deleting the spelling veto would miss an unchanged target competing for the same default or version. A weaker package contract can enumerate the queries it promises, derive each original winner, translate its name and require the resulting winner to agree. Complete lookup also depends on visibility, the scope searched, weak binding policy and GNU unique symbols. Hashing pairs of name and version can group explicit requests in expected linear time, but supplies neither those query classes nor their winners. This comparison establishes no smaller replacement for the guard at the stronger scope. The public Lean theorem itself certifies the object-local reading. [Guard and publication theorem](../../../editor/Editor/SymbolRename.lean#L35) · [glibc eligibility and binding](../../denotation/typed-relocations/references/glibc-2.40-dl-lookup.c#L466)

## Which original answers can share a translated lookup key?

For every enrolled query, take its original answer and its translated key. A key distinguishes the effective scope, lookup operation, binding phase, translated name and requested version whenever they affect the promise. The measured versionless JUMP_SLOT queries share one translated key but require 11 and 22. Explicit V1 and V2 lookups have distinct keys. An enrolled failed lookup carries the answer `none`. The absence of a row leaves the key unconstrained. [Original glibc observations](unchanged-index/replay.py)

Mathlib's `Function.FactorsThrough` gives the criterion directly. Answers must agree on all rows with the same key. Its `extend_apply` uses classical choice to construct an extension. The existing finite coordinate solver computes such an extension and keeps the supplied default function outside enrolled keys. The following complete Lean 4.36.0-rc2 example type-checks against Mathlib `25af27fb70` and the existing project module. The controls fix the common scope and phase and show only the key components needed to distinguish the cases. [Mathlib factorization and extension](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Logic/Function/Basic.lean#L846) · [Executable extension and frame](../../../theory/ElfTheory/Coordinates.lean#L86)

```lean
import ElfTheory.Coordinates
import Mathlib.Logic.Function.Basic

open ElfTheory Coordinates

def demands (rows : List (K × V)) : Request K V :=
  rows.map fun (k,v) => (.inl k,v)

theorem solves_iff_factors [DecidableEq K] [DecidableEq V] (defaultAnswer : K → V)
    (rows : List (K × V)) : (solve? (demands rows) defaultAnswer).isSome ↔
      Function.FactorsThrough (fun r : {p // p ∈ rows} => r.val.2) (fun r => r.val.1) := by
  calc
    _ ↔ Consistent (demands rows) := by unfold solve?; split <;> simp_all
    _ ↔ _ := by
      simp [Consistent, demands, Function.FactorsThrough, Subtype.forall]
      grind

def realizable [DecidableEq K] (rows : List (K × Option Nat)) :=
  (solve? (demands rows) (fun _ => none)).isSome

#guard !realizable [("vBA", some 11), ("vBA", some 22)]
#guard realizable [(("vBA","V1"), some 11), (("vBA","V2"), some 22)]
#guard !realizable [("vBA", none), ("vBA", some 22)]
#guard realizable [("vBA", none), ("vBA", none)]
```

The example adds 24 research lines and zero public dependencies. The theorem assumes the enrolled rows and their answers. It supplies a finite specification of collision compatibility. Deriving those rows from ELF visibility, versions, scope order and relocation lookup, then realizing their common answer in the final loader, remains the work of a symbol-rename command. The finite solver checks pairs of rows; the broader command's two hash maps avoid this quadratic comparison. There is no measured retirement of its collision check. [Existing guard and fresh publication](../../../editor/Editor/SymbolRename.lean#L35)
