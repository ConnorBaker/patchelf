# Can a flagged first name use the old DYNAMIC terminator?

**Reject the shared terminal insertion for first SONAME and first RUNPATH.** Both changes can use an existing string, keep the original linked pool byte for byte, and leave every byte before the original NULL unchanged. A GNU library still observes a different value when it reopens its own file and reads through that NULL. Upstream explicitly describes such fixed-offset readers as users of `--no-clobber-old-sections`. The library needs no symbol describing the bytes it reads. [Manual](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/patchelf.1#L145-L150) · [Package reader](../../whole-table/library.c) · [Commands and observations](results.json.gz)

On these inputs upstream grows both the string table and the DYNAMIC table. It appends the requested spelling even when already resident, inserts its tag at the head of the new active table and suppresses the fill of the old extents. All six outputs retained every byte of both original sections, including dormant bytes beyond the terminator. A different physical encoding could satisfy that observation. There is one necessary condition here. Leaving the old stopped sequence unchanged and starting the active decoder at that same file offset yields the old sequence again. A writer which retains that reading must give the active decoder a different sequence. It need not reproduce upstream's index choice or allocation sizes. [SONAME writer](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1670-L1695) · [RUNPATH writer](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1935-L1969) · [Old-section fill](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L712-L753) · [Stopped-table law](../../../../../../editor/Editor/TerminalRow.lean)

| Original GNU DSO and requested first tag | Flagged upstream | Selected Lean 7b4c15186 | Terminal candidate |
|---|---|---|---|
| SONAME `libnewname.so.1`, no declared reader of either cell | Keeps original stop, new string index 329 | Refuses | Overwrites original stop, reuses index 237 |
| RUNPATH `$ORIGIN`, no declared reader of either cell | Keeps original stop, new string index 329 | Refuses | Overwrites original stop, reuses index 321 |
| Same two requests with declared object on first active tag | Preserves observed NEEDED tag 1 | Refuses both | Preserves tag 1, overwrites original stop |
| Same two requests with declared object on original stop | Preserves observed tag 0 | Refuses both | Refuses both, sentinel destination intact |

The original DYNAMIC starts at 64944. At 65360 its stop is `(DT_NULL,133)`, followed by the dormant cell `(77,99)`. The candidate permits writes only to those two 16-byte cells. Four physical bytes change for SONAME and five for RUNPATH. The former stop becomes the requested tag and original resident index. Its successor becomes the stop. Upstream's active tables start at 133144 and 133136 respectively. The source library's fixed-offset reader retrieves all original bytes on upstream success and detects the altered stop on every candidate success. The declared tag values in the table were independently read through glibc symbol lookup. [Fixture and checks](replay.py) · [Earlier head/terminal proof and controls](../README.md) · [Earlier active owner movement](../../owner-move/README.md)

Both successful writers load the moved private provider and call it for 17. The SONAME is found by `RTLD_NOLOAD`. Before adding RUNPATH the original library requires a supplied directory. Afterwards moving the only provider out of the new `$ORIGIN` makes loading fail. Repeating every command with its supported original-name print and `--print-needed` preserves status, stderr, complete output bytes and guest readings. On rejection only the scheduled original print is emitted. These request strings contain no Nix store reference. Existing-name cases have a different storage obligation. [Runtime calls](../../whole-table/guest.py) · [Existing SONAME with the flag](../../qualified/shared/soname/README.md)

The comparison adds ten ordinary Lean lines on 7b4c15186 (3,887 to 3,897) across two existing public paths. It reuses the terminal constructor and its retained-read checks, then compares the original and final bytes on both sides of the two cells. Zero production lines were selected. The result covers these isolated commands and GNU DSOs. No full suite or broader source-success theorem was run on the rejected candidate. [Patch](candidate.patch) · [Earlier whole-table alternatives](../../whole-table/README.md)

## Reproduction

Use the repository's pinned Lean toolchain, a GNU little-endian ELF64 host, host C/C++ compilers and GNU ld. The recorded host was AArch64. Keep the two builds in one temporary directory. The replay compiles upstream 2b4b49d36 directly from Git and builds the package, runs 36 editing commands, reopens their outputs and removes its package trees. The receipt records SHA-256 per binary and destination, stdout, stderr and the actual process observations. [Replay](replay.py) · [Recorded receipt](results.json.gz)

```sh
repo=$(git rev-parse --show-toplevel)
packet="$repo/research/compact-editor/shared-path-inventory/no-clobber/first-soname/flagged-terminal"
stage=$(mktemp -d)
trap 'rm -r "$stage"' EXIT
git archive 7b4c15186 editor | tar -x -C "$stage"
(cd "$stage/editor" && lake build patchelf)
cp "$stage/editor/.lake/build/bin/patchelf" "$stage/baseline"
(cd "$stage" && patch --fuzz=0 -p1 < "$packet/candidate.patch")
(cd "$stage/editor" && lake build patchelf)
python3 -B "$packet/replay.py" "$repo" result.json baseline="$stage/baseline" candidate="$stage/editor/.lake/build/bin/patchelf"
```
