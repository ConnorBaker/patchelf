# One RUNPATH word can satisfy two different ADD requests

Both originals have linked RUNPATH `$XRIGIN`, loaded RUNPATH `$ORIGIN`, and the same physical path-index word. The argument is `x`. If a caller enrolls **each role's own** append, the requested values are `$XRIGIN:x` and `$ORIGIN:x`. They can be written with a single index change on one of the two files.

| Source | Linked indices for `$XRIGIN:x` | Loaded indices for `$ORIGIN:x` | Shared stored index |
|---|---|---|---|
| Disjoint | 54 | 27, 44 | None |
| Aligned | 44, 54 | 27, 44 | 44 |

The DSO and its provider are built by GNU cc/ld. As in the earlier control, the DYNAMIC section links to an independently backed STRTAB. We reserve bytes using a longer link-time SONAME and shorten its first-NUL spelling to `$ORIGIN:x` on both inputs. Only one unreferenced byte of the linked table differs between the two final sources (file offset 65634, O→X). The existing named, linked and loaded path and dependency observations are identical across the pair. Every requested string is available in its own pool even in the disjoint case. Index 44 is also a suffix of the unused linked string starting at 37 (its preceding byte is `!`). [Original construction and complete index sets](replay.py)

On the aligned file the existing production planner and writer choose 44 across the one linked and ten loaded sites. One file byte changes at offset 65256, taking the shared index from 65 to 44. The final linked NEEDED stays `zibpkgdep.so`, the loaded NEEDED stays `libpkgdep.so`, and SONAME stays `$ORIGIN:x` on both. Fresh checks cover the enrolled ordered strings and symbols, numeric policies, initial object values, relocations and versions. Fresh glibc loads the library after its entire directory moves and its exported `value()` calls the relocated sibling provider, returning 37. Withdrawing that provider makes the original and output fail to load. All source and published controls pass selected validation. [Exact bytes, projections and outcomes](results.json.gz)

## The differing contracts

* Upstream `2b4b49d36` reads the named path, appends, and publishes the same bytes as literal SET of `$ORIGIN:x`. The loader gets that requested path. The emitted index lies beyond the linked pool and its path lookup fails.
* Selected `92d3438f4` and the ordinary-first candidate `f64a5ad67` both refuse plain ADD on both files and preserve the destination. The latter requires agreement of the predecessor spellings before trying the uniform SET fallback. Their literal SETs succeed and give **both** roles `$ORIGIN:x`. This gives a valid uniform result even though their predecessor paths differed.
* The per-role operation above gives each role its own appended path on the aligned source. Its disjoint-source refusal is necessary **for unchanged pools and this one shared word**. Splitting the physical row or replacing/extending a pool changes the feasibility problem. A runtime-only caller, a caller requesting a single named spelling everywhere, and a caller enrolling independent appends can therefore accept different results. The experiment selects no universal default.

## Existing implementation and proof

`commonIndex` specializes core `List.find?_isSome` to the real `PathIndex.choose`. A stored-index choice exists iff its preferred old number satisfies all the field's readers or a number below the pool/encoded-field bound does. `PathIndex.fits` groups readers by physical field and tests **each reader's own** goal at the candidate number. It also distinguishes raw counted storage from C strings; this application uses only plain `x`. Existence of a common index settles the numeric choice. Realizing it still requires usable table geometry, permission for the other assignments and equality on protected spans. This application obtains those from the existing `MappedPathSet.prepare` and `assignPathIndices` and checks the actual file's freshly elected meaning.

The 44-line leaf includes the theorem, source acquisition, fresh checks and file driver. It imports the unchanged `Patchelf.CLI` and `Patchelf.Elf.MappedPathSet`. `mapStrings` already accepts the role-dependent function for the expected meaning. `assignPathIndices` already takes the corresponding vector of goals. The current AArch64 `MappedPathSet.stored` supplies only a uniform text. No second writer, new normal command, or general original-source publication theorem is needed for the comparison. The driver restricts sources to one present readable path per role and a single common physical field. Duplicate and absent paths would need their own upstream occurrence semantics. [Actual theorem and consumer](Index.lean)

Run `python3 -B replay.py SDK_BIN F64A_FLAT_PREFIX SELECTED_NATIVE UPSTREAM_NATIVE`. The replay authenticates the four relevant interfaces and both native hashes, kernel-checks the new leaf, regenerates both sources, and compares 14 actual outcomes including relocation and withdrawal. The earlier packet supplies the reference build metadata and generator. [Original transfer comparison](../README.md)

## Choosing between two common indices

The original RUNPATH field contains 65. Give the loaded pool another copy of its requested spelling at 54. The linked reader now permits 44 or 54, and the runtime reader permits 27, 44 or 54. The ordinary finite solver prefers 44. Both 44 and 54 pass the same fresh Lean path, name, policy, object, relocation and version checks. After the entire package directory moves, a fresh glibc process loads each file and its sibling provider returns 37.

A separate experimental package client uses glibc’s `dlinfo(RTLD_DI_LINKMAP)` to read bit 3 of the live `DT_RUNPATH` index. The original and 54 have that bit clear. The file with 44 has it set. This extra reader explicitly observes representation. It supplies a counterexample to picking the first path-compatible index and claiming that every satisfiable additional package requirement has been met. For this particular observer, intersecting the permitted indices with `{i | i &&& 8 = 0}` before choosing yields 54. The second output is a separately constructed witness checked on the same original. The tested production index selector still chooses 44. [Three glibc calls and exact file hashes](observed-index.json) · [Reproduction and fresh Lean checks](observed-index.py).

Run `python3 -IB observed-index.py SDK_BIN F64A_FLAT_PREFIX` on the same AArch64 glibc system as the main reproduction.
