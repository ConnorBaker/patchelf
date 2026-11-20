# Three i386 dependency replacements

The source command replaces `libchoice.so` with `other.so`. The package supplies both versioned libraries. The source program calls `choice@VER_1` and exits 35. All three edited programs exit 88. The pure `NeededReplacement.foreignReplace` and the ordinary `--replace-needed` command emit identical bytes on each input at both `53ef05a0` and `797e1886`. [Earlier binary results](53ef05a0.json) · [Successor results](797e1886.json)

| Source | Physical stored assignment | Additional writes made by the selected branch | Actual result |
| --- | --- | --- | --- |
| Ordinary GNU-linked executable | Dependency index at 12104 and version provider index at 448 both change from 8 to 27 | None | The stored candidate already satisfies both mapped interpretations |
| Operative split tables | Dependency index at 16216 changes from 8 to 31 | The fitted candidate supplies the mapped dependency word at 28504. The subsequent repair updates the provider word at 21924. | Three low bytes change |
| Same split tables with runtime `DT_VERNEEDNUM=0` | Same | Same | The elected chain still contains the requirement |

On the two split sources, the first stored candidate passes operand retention. It fails the mapped dependency-name check even after repairing its provider alone. The fallback fits the two dependency indices. Its first version-provider check fails, so it repairs the provider and reopens both tables. For the ordinary object the existing spelling comes from its RUNPATH. The independent fitted branch refuses its version-table layout. The stored branch succeeds directly. [Actual stages](stages.txt) · [Probe](Trace.lean)

Source assignments are licensed in all three cases. The ordinary source has five no-cache frame spans and 32 query support spans. The split sources each have five and 23. The two registered interpretations originate at 52 and are both recorded. Each selects a single version-1 provider with one auxiliary, hash 5941281, flags 0, version index 2, and name `VER_1`. The successor's actual VERSYM readers return both symbol ordinals with names absent and `choice`, and halfwords 0 and 2, before and after every edit. These inputs establish nonidentity examples for a source-usefulness theorem. The stored license alone already admits the split source whose first producer fails. [Source assignments](source-resources.txt) · [Version reads](version-reads.txt)

## Reproduce

The replay builds the ordinary executable from [start.s](start.s) using GNU i386 as and ld, then recreates the zero-count control from the operative fixture. Use the `operative` executable and the `a` provider directory produced by the [mapped-version-need fixture generator](../compare.py). The project argument is a built `lean` checkout at `797e1886`. The cross prefix contains the GNU i386 tools and sysroot. The replay verifies the generated source hashes, complete branch outputs, original-source resources, version observations, public commands and guest exits. The evidence uses little-endian ELF32 on QEMU i386 with the specified providers.

```sh
python3 replay.py --project "$project/lean" --lean "$lean" --cross-prefix "$cross_prefix" \
    --qemu "$qemu_i386" --operative "$fixture/operative" --providers "$fixture/a" --work "$new_work"
```
