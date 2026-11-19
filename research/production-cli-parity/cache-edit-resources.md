# Cache-edit cost and executable equality

The earlier AArch64 suite recorded 6.094 seconds for cache edits on Lean
12934ae and 105.846 seconds on ce64dc3. Serial replay on the same compiler
inputs does not reproduce a slower ce64dc3. Both executables produced
byte-identical results for all nine cases. The known cost is a large
file-layout choice followed by repeated comparisons of its bytes.
[Input, output, time, CPU, fault and build records](cache-edit-resources.json)

## Where the file grows

The upstream test starts from a 73,112-byte ELF. Setting its RPATH to the
test's `libsA` directory retains that size in both Lean revisions. The
last original writable LOAD has 672 file bytes and 16,777,896 memory
bytes. The difference is zero-initialized memory. The cache constructor
places the program table beyond the highest memory address and uses the
first LOAD's file-to-address displacement. For this file the displacement
is zero. The chosen PHT starts at file offset 16,973,824, requiring
16,900,712 padding bytes. The complete emitted file is 16,977,336 bytes.
This placement permits the first-image-base and mapped-table interpretations
to reach the same PHT. The large gap is a cost of this placement family.
[Cache construction](../../lean/Patchelf/Elf/ResolutionCache.lean),
[upstream script](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/build-resolution-cache-edits.sh)

On the exact Lean path-prepared input the reference emitted 199,785 bytes.
Its 144 cache-note bytes matched Lean's, including the descriptor. The
reference placed that note at offset 131,072 and Lean at 16,974,440.
The numeric PHT displacement and padding are therefore realization resources.
The selected optimization preserves *every* output byte. Reducing file size
is a separate construction problem involving runtime PHT selection and
coverage, page permissions and overlap. [Measured headers and note
hashes](cache-edit-resources.json)

## Same inputs and real program calls

We copied immutable stage inputs before every normal CLI call, used the
same request and recorded whole-file SHA-256 afterward. The matrix includes
the C reference, both historical Lean cuts and the two comparison
implementations. We reversed the within-case order on the second pass.
The regular script also ran separately for each of the following three
executables on the original 63 fixture hashes, in the original working
directory, with the same nine tool digests. All nine emitted object hashes
and LOAD geometries agreed across those three runs.

| Single official script, in execution order | Driver elapsed (s) | User CPU (s) | System CPU (s) | Minor faults |
| --- | ---: | ---: | ---: | ---: |
| 12934ae | 123.62 | 6.10 | 54.21 | 4,727,448 |
| Explicit comparison, a521758 | 59.43 | 4.67 | 33.39 | 2,759,052 |
| ce64dc3 | 66.28 | 6.54 | 42.73 | 4,015,167 |

The driver times include installing and hashing the executable and fixtures.
They use a different endpoint from the earlier adjacent log timestamps. The
host had concurrent work. Compare CPU and faults as well as elapsed time;
two observations do not characterize a timing distribution. The unchanged
file hashes and the interpreter proof establish exactness independently of
timing. Returning a cached file from an absent-NEEDED removal exercises
whole-image equality even though it changes no bytes. [All bounded
measurements](cache-edit-resources.json)

## Selecting the equality interpretation

Lean 4.29.1 derives `BEq ByteArray` from its array representation.
The standard library specifies slice equality as equality after extracting
the two slices. Its native implementation checks sizes and compares the
bytes with `memcmp`. Full slices have the same contents as their underlying
arrays. We prove equality of the two `BEq` instances in Lean and give the
compiler that equation with `@[csimp]`. Source clients continue to write
ordinary equality. The pinned proof uses only `propext`, `Classical.choice`
and `Quot.sound`. [Selected theorem](../../lean/Patchelf/Elf/FileTrailer.lean),
[byte-array instance](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Init/Data/ByteArray/Basic.lean#L23),
[slice specification](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Std/Data/ByteSlice.lean#L185),
[native interpretation](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/runtime/byteslice.cpp#L15),
[compiler replacement rule](https://github.com/leanprover/lean4/blob/f72c35b3f637c8c6571d353742168ab66cc22c00/src/Lean/Compiler/CSimpAttr.lean#L65)

* Changing seven flag-file comparisons but leaving the trailer reader's
  whole-file test alone reduced median elapsed time for the large no-op
  from 3.301 to 1.408 seconds in one paired series. Including the trailer's
  own comparison further reduced it to 0.277 seconds against 5.717 seconds
  in a different paired series. The full file remained byte-identical.
* The explicit a521758 implementation rewrites eight source comparisons
  and adds 19 lines while removing eight across two files. The selected
  52c4f01 implementation adds 13 lines in one file, including the import
  that exposes the pinned slice definitions to the proof. Its net addition
  is two lines greater. It requires zero comparator edits in callers. The
  nine source-reverse modules contain 22 generated calls to the ordinary
  byte-array comparator on ce64dc3, 11 on a521758 and zero on 52c4f01.
  The selected flags module emits 12 native slice comparisons. The trailer
  also benefits when comparing subranges it has already extracted.
* A rewrite targeting only `ByteArray.instBEq.beq` compiled and proved but
  left both ordinary comparisons in generated code for the real trailer
  module. Rewriting the entire `ByteArray.instBEq` instance reached both
  calls. A different proof replacing the general splice by a bounded native
  copy preserved bytes but produced mixed per-action timings, including a
  slower removal in one ordering. It is excluded from the selected change.
* With the final three implementations paired in reverse order on the same
  cache image, ce64dc3 completed the no-op in 3.121 and 1.741 seconds,
  a521758 in 1.065 and 0.055 seconds, and 52c4f01 in 0.227 and 0.057
  seconds. Both optimized implementations preserve the 16,977,336-byte
  result; neither changes placement or releases the 64 MiB padding bound.
  [Raw per-call observations and compiler output hashes](cache-edit-resources.json)

## Replaying the selected observation

Use the private upstream fixture build and pinned tools described in the
[package comparison](README.md). The official script assumes it owns its
scratch and program directories. Run the same pristine fixture directory
sequentially for each executable.

```sh
python3 run-parity.py --repo "$REPO" --src "$FIXTURES/up" --build "$FIXTURES/build" \
  --exe "$BIN" --output "$NEW_OUTPUT" --tool-path "$TOOL_PATH" --only build-resolution-cache-edits
```

For the bounded no-op, copy the script's original `main`, set its RPATH
to the exact `libsA` path recorded in the JSON and build the cache. Make
a fresh copy of those bytes for each candidate, time
`--remove-needed libabsent.so` in place and compare the before/after
SHA-256. Running in a different directory changes the RPATH request.
Both optimized builds here began in separate never-trial directories
with the verified ce64dc3 build inputs. Each deleted the generated
artifacts of every affected source-reverse module and the executable
before rebuilding both the library and CLI. All nine expected module
builds were logged in each case. [Source, executable and build-log
hashes](cache-edit-resources.json)
