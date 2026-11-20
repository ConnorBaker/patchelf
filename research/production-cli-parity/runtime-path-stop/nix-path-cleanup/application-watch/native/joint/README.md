# Qualified byte assignments and the ordinary-first chooser

Two stripped GNU-linked AArch64 DSOs export `read_hash(i)`. One loads from the original RUNPATH hash, the other from an independent copy. Both contain the requested `$ORIGIN/new` as a complete stored spelling. The test runs the earlier and joint choosers with the actual ba409 preferred setter, materializes assignments returned by the joint source qualifier separately, then reopens each file. The native harness derives the watched addresses from linked code and the dynamic table. [Fixtures and native observers](../README.md).

| Requests | Earlier and joint choosers | Materialized source plan |
| --- | --- | --- |
| All 17 original requests | 13 writes, four refusals. The accepted files, diagnostics, destination preservation, glibc observations, print output and Nix scan agree across the two callers. | 11 writes, six refusals. Five files equal their public result. Six differ. |
| Full borrowed hash, with or without its accessor code | The app returns every original byte. Nix finds the old dependency. | Same whole file, SHA-256 beginning `86b58f52`. |
| Empty watch on borrowed hash | The app returns NUL and 31 X bytes. | The app returns 32 X bytes. Both outputs drop the reference. |
| Independent copy only, in five admitted watch combinations | The app returns the original hash and Nix finds it. | The same observations hold with a different output file. |
| DYNAMIC index only, both inputs | Ordinary output preserves the index and edits the spelling. | Fixed index retarget conflicts with this eight-byte watch. |
| Unmapped address or old path hash plus index | Both callers refuse and retain the destination. | Source preflight refuses and retains the destination. |
| Two additional absent-text requests | Outside the 17 public controls. | Both source preflights refuse. |

The chooser reaches the certified branch on five concrete requests: the full borrowed hash, that hash plus code, its first byte, its last 31 bytes, and both independent and path hashes. The first chooser stage succeeds on eight requests. Two fail original address acquisition and two reach the final fallback and refuse.

Each of the six differing pairs has exactly 14 differing bytes. The public candidate writes the path at index 23 and sets the DYNAMIC section size to 128. The qualified candidate points to index 11 and keeps the original size of 208. The differing file offsets are 455–466, 65320, and the low byte of the section size (65960 or 66032). The runtime DYNAMIC size is 208 in both files. In each materialized success, the native observations read the requested intervals in both lazy and eager binding modes. The Linux host had 4 KiB pages. The separate Lean origin read re-elects each requested physical span on every accepted file for each of 4, 8, 16, 32 and 64 KiB page sizes.

## Replay

Use the AArch64 Linux native environment and the fixtures, scanner and ordinary printer from the parent packet. Run the parent matrix once with the previous chooser's sealed Lean search path, and again with the joint chooser's sealed path. `LEAN` names the pinned Lean 4.29.1 binary. Each result directory must be new.

```sh
LEAN_PATH="$OLD_IMPORTS" python3 ../matrix.py "$LEAN" "$WATCH_MAIN" "$SOURCES" "$NIX_SCANNER" "$PRINTER" "$WORK/old"
export LEAN_PATH="$JOINT_IMPORTS"
python3 ../matrix.py "$LEAN" "$JOINT_MAIN" "$SOURCES" "$NIX_SCANNER" "$PRINTER" "$WORK/current"
python3 materialize.py "$LEAN" "$WORK/old" "$SOURCES" "$NIX_SCANNER" "$PRINTER" "$WORK/qualified"
python3 compare.py "$LEAN" "$SOURCES" "$WORK/old" "$WORK/current" "$WORK/qualified" "$WORK/comparison"
gzip -dc result.json.gz | cmp - "$WORK/comparison/report.json"
```

The report distinguishes the source qualification, public status, actual chosen route, whole-file identity, native bytes and Nix reference for each request. Its origins field records file offsets and bytes after independent source and target election.
