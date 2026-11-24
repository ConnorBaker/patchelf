# Retiring a pathname in a moved string table

On the GNU shared library in the upstream suite, bare SET now changes the search path, keeps the dynamic symbol, and passes all three string-inventory checks. The selected Lean editor kept a fourth printable copy of the old spelling. The candidate releases bytes at the old file origin when the table has moved and the elected readers permit it. The active symbol still reads its name from the new table. The keep flag retains the selected editor's full output on every previously accepted core edit. Upstream documents that flag for programs that read their own headers at a fixed offset. [Upstream manual](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/patchelf.1#L145) · [Upstream GNU test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/shared-rpath.sh) · [Candidate source](editor.patch)

The observations below come from the same compiled file. Two controls turn its symbol into a declared object at the old pathname and change only that object's extent between four and fourteen bytes. The location is both file offset and image-relative virtual address `0x349`. A separate process resolves the symbol and calls the library. On stock it also reads all fourteen bytes directly at the old address. The table gives the old bytes after the first bare SET. [External reader](../watch.c) · [Replay and assertions](replay.py)

| Original consumer | Upstream 2b4b49d36 | Selected 510192a2d | Candidate 611caa82 |
|---|---|---|---|
| Stock, external address reader | 14 `Z` bytes | `a_symbol_name\0` | 14 zero bytes |
| Four-byte declared object | 14 `Z` bytes | `a_symbol_name\0` | `a_sy` and ten zero bytes |
| Fourteen-byte declared object | 14 `Z` bytes | `a_symbol_name\0` | `a_symbol_name\0` |

For stock and the four-byte object, bare SET gives GNU `strings` counts of 3, 3 and 3 for the old spelling across long, short, and long-to-longer edits. Only the last output has a printable run of eight Xs. A declared fourteen-byte object forces the candidate to keep a fourth complete spelling. With the flag, all three tools keep the original fourteen bytes. On long-to-longer, upstream leaves five copies and two X runs, while both Lean editors leave four and one. Each print+SET invocation prints the original path and emits the same file as its SET-only counterpart. The external stock reader can distinguish all three bare outputs while their exported function still returns 73. [Upstream section writes](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L715) · [Exact files and results](reference.json.gz)

The optional retirement can decline **after** a successful placement. Two padded GNU libraries differ in the backing of one readable LOAD. On one, all five original page sizes still supply the placement readers, and the candidate changes the old pool bytes. On the other, moving the pool brings the 8 KiB world into scope. Its table reads cannot be inspected there. The candidate returns the selected editor's entire intermediate file byte-for-byte. Both outputs print the new path and both libraries execute. The probe runs the placement reader on the actual intermediate and compares its choice with the actual public writer. [Stage probe](Stage.lean) · [Paired source construction](replay.py)

On an installed Nix zlib, the scanner and the actual dlopened provider supply different observations. For a private build-store path, upstream and the candidate remove its hash on both successive SETs. When the path shares its terminator with a symbol, upstream retains the old hash on both steps. The candidate erases the unused prefix and keeps the symbol. Both tools load the two requested replacement providers. The receipt includes the rerun on `611caa82` with the installed Nix reference scanner. Its older `nix.log` entry records the preceding `2224b3e5` experiment. [Nix package and scanner checks](../replay.py) · [Recorded inputs and results](reference.json.gz)

## Scope and cost

The original general `Dynamic.edit_reads` guaranteed that both the old and active file windows held the same retirement bytes on every success. Bare SET now permits the detached old window to differ. `releasedViews` derives the expected old bytes from original roles and protected extents, checks both windows in the emitted file, and reads its names again. `edit_kept_paths` retains the original stored-window guarantee for keep mode. The fitting-path and Nix constructors still return the stronger original guarantee on their same-origin placements. The wheel's growing replacement carries no path retirement at that step. [Editor law](editor.patch) · [Five proof clients](clients.patch)

For arbitrary source bytes, request, page selection and flag, the separately checked migration proves that the two core edits return the same error or both succeed. With the flag their successful bytes are identical. Subsequent public phases may consume a changed bare output. The migration compares the two core edits; the replay exercises real subsequent phases. All 33 registered theorem types remain byte-identical and pass a fresh kernel check. [Quantified law](Qualification.lean) · [Literal predecessor extraction](inclusion.py)

The source comparison is ordinary `510192a2d` with proof distribution `a4d63af43`. The candidate has 4,051 ordinary Lean lines, 680 further product proof-module lines and 2,340 direct proof-client lines, totaling **7,071 versus 7,018**. The delta is 49 ordinary and four proof lines. The 36-line historical proof and 32-line replay are separate comparison costs. C++ and Lake stay at 101 and 18 lines. The fixed upstream suite recorded 64 passes, one failure (`invalid-elf.sh`) and ten skips; its predecessor had 63, two and ten. The maintained suite ran 714 candidate calls, 98 foreign guest launches and ten scanner calls. [Source-bound suite and denominator](reference.json.gz)

The independent original-file constructor now reaches the ordinary quiet SET on the four- and fourteen-byte subscribers and the working shadowed fallback. Its returned writes describe the first-stage file. A further proof handles the actual single-path selection on a GNU importer with a live NEEDED provider. [Source and public file theorem, limits and exact output comparison](source-publication/README.md)

## Reproduction

Apply both patches to a clean `a4d63af43` archive. From its `editor` directory run `lake build patchelf` and `./proofs/check` with the pinned SDK. With GNU ELF64 little-endian tools and glibc, the following commands run the three binaries, the fixed-address observer, the intermediate election and the historical kernel comparison. Append the Nix scanner and a zlib store directory to the first command to exercise the package scan. The scanner build is documented in the editor. [Scanner instructions](../../../../../editor/README.md)

```sh
python3 -B replay.py "$UPSTREAM" "$SELECTED" "$CANDIDATE_EDITOR"
python3 -B inclusion.py "$REPOSITORY" "$CANDIDATE_EDITOR"
```
