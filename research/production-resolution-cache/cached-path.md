# Changing the search path of a cached package

For a changed spelling, the requested result has the new path in the selected mode, the original dependency and SONAME readings, and the original foreign notes. The derived cache disappears. ADD first appends to the original effective spelling with the selected editor's existing path operation. Upstream retags RPATH or RUNPATH before checking string equality. On the GNU fixture, requesting the original spelling in either mode preserved the cache and produced the requested tag. The changed-spelling constructor leaves this separately observed case to a preserving operation. [Upstream path operation](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1884-L1906) · [Two independent tag and note reads](cached-path.py)

The cache-erasure meaning removes the specified section packet and its suffix from an overlapping program note. Removing a segment consisting entirely of the cache also removes that carrier. The suffix length determines how much of each original page world's independently mapped payload survives. Every other opaque section, segment and page payload retains its original bytes, including padding. The input condition requires a canonical packet and matching singleton runtime and named descriptors. [Original-file interpretation](CachedPath.lean#L12) · [Note election](../../editor/Editor/ResolutionView.lean)

The program takes the actual output of the existing eraser and runs the existing path inverse on those bytes. Its final check reopens the new file. It enrolls the original object's and relocation readers through the original LOAD mappings and compares the bytes they read. The unchanged LOAD mapping test preserves file origins and permissions for the declared page worlds. Enrolling the whole original file rejected both successful modes on an ordinary executable. The bounded comparison coalesces changed original bytes into runs with one traversal and one allocation per run. The file length is fixed. If both constructors exposed their existing write schedules, these runs could be narrowed to the union of the touched intervals. The current public path setter returns bytes. [Composition and final reads](CachedPath.lean#L38) · [Original subscribers](../../theory/ElfTheory/Removal.lean#L97) · [Mapping law](../../theory/ElfTheory/LoadMapping.lean#L49)

The returned dependent pair proves the final reading on success. Once erasure gives the intended remaining foreign carriers, `Addition.PathReads.notes` transports that observation through the path change. The fitting theorem binds the actual path winner and derives its final note equation. It still assumes successful original erasure, the projected foreign notes on that intermediate, fitting capacity, and the original-to-final subscriber, LOAD, dependency, SONAME and path checks. An independently sufficient resource on the original cached file for all of those conditions remains open. The native replay identified the exact ordinary winning fitting file on the RUNPATH package. [Composition proof](CachedPath.lean#L65)

Can the selected BUILD equation be used in reverse? All five cached path edits in the four scripts using the selected builder satisfy its exact converse. They retain one program-note carrier through the edit. All five using the C++ builder have three such carriers before and two afterward. The selected forward equation appends to an existing carrier and preserves their count. The foreign-note subtraction admits both groups and keeps the order and independent mapped contents of the other carriers. Replacing that function with the eight-line converse would lose the entire tested upstream-produced class. [Compared equations](CachedPath.lean#L28) · [Selected BUILD equation](../../theory/ElfTheory/CacheBuild.lean#L57)

The restriction can also be checked without a fixture. Projecting the selected request onto the number of program-note carriers gives the original count for every valid index. Lean checks this with the actual producer definition and the library law for the length of `List.set`. The three-to-two package result above therefore challenges the chosen target itself.

```lean
open Editor.ResolutionNote ElfTheory.CacheBuild
example (sections : List ByteArray) (programs : List (ByteArray × List (Option ByteArray)))
    (i : Nat) (desc record : ByteArray) :
    (requested (some ⟨none, []⟩, some (sections, programs)) desc record i).bind
       (fun state => state.2.map fun carriers => carriers.2.length) =
    (programs[i]?).map (fun _ => programs.length) := by
  cases found : programs[i]? with
  | none => simp [requested, found]
  | some pair => obtain ⟨bytes, worlds⟩ := pair; simp [requested, found]
```

## Replays

The non-PIE executable loads its provider from an absolute old or new directory in a clean environment from `/`. Both forced RPATH and default RUNPATH changed its exit from 31 to 79. Withdrawing the new provider directory gave exit 127. The GNU build ID remained byte-identical. An exported symbol defined in the cache section originally read 6 and caused refusal with preservation of the destination. An exported symbol over the GNU build ID read 4 before and after. Two further sources register the same absolute one-byte object at neighboring addresses. Reading the first byte of the cache's owner-length field (6) vetoes erasure. Reading the next byte (0) permits it and the guest still reads 0. The selected REMOVE and dependency REPLACE on the original package each realized the same foreign-note equation, with guest exits 127 and 79 respectively. [Build, argv and file controls](cached-path.py)

The two private dispatchers route cached SET and ADD to the research command. They use respectively pinned C++ or the selected Lean command for BUILD, and the selected Lean command for every other operation. In the all-Lean dispatcher every ordinary BUILD including repeats, stale errors and force conflicts uses the native `518e369e` at `0024dfa8a`. The four unmodified upstream scripts gave the same outcomes for the two builders.

| Upstream script | Full script | Cached path edits |
| --- | --- | --- |
| build-resolution-cache.sh | PASS | The replacement path can be built again |
| build-resolution-cache-stale.sh | PASS | An unresolved search path invalidates the previous cache |
| build-resolution-cache-symtab.sh | PASS | Longer path, unchanged section symbols and successful execution |
| build-resolution-cache-edits.sh | FAIL | SET, ADD and REMOVE pass, then the selected command refuses SHRINK |

The final research executable had SHA-256 `72a079ad4450d92aa99d539ab9036c8e5e32ee8ee5bd4296916e1fd6c85ce0f4`. Its module passed `leanchecker`. These are dispatcher measurements. The selected public command's own coverage is recorded in its separate receipt. The research module has 116 physical lines and 6,205 bytes including both equations, proofs and its comparison entry. All imports already belong to the selected command. This experiment retired zero production lines. Existing REMOVE and REPLACE could share the foreign-note operation, but their erasure, relocation, or successful-publication proofs are additional obligations. The 172-line Python replay is separate. [Whole-script dispatcher](cached-path.py) · [Selected public receipt](../../theory/tests/upstream-suite.json)

To replay, run `python3 -B research/production-resolution-cache/cached-path.py /path/to/pinned/patchelf --fixtures /path/to/configured/upstream/tests` with the selected SDK on PATH. The script creates its own private copies and removes the package, linked binary and temporary trees.
