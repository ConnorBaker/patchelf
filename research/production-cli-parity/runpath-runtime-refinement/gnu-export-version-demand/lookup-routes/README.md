# Preserving the selected export through a dependency rename

Acquiring every potentially selected dynamic symbol still allowed a package rename to change the function called by a consumer. In the strongest example, glibc selected one of two definitions of `answer@V1`. The exported function returned 35 before the edit and 88 afterward. Both definitions, both version words and the set of reachable symbol ordinals stayed byte-for-byte or numerically equal. Only their encounter order changed. [Generated inputs and real returns](results.json) · [glibc's ordered lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L390-L461)

| Runtime lookup | Original | `c7e8e234` edited | `72a39286` edited |
| --- | --- | --- | --- |
| GNU `agmuAVEC@V1` | 35 | missing | 35 |
| SysV `answer@V1`, single matching definition | 35 | missing | 35 |
| SysV `answer@V1`, matching definitions with distinct code | 35 | 88 | 35 |
| Same source with both definitions at the same function address | 35 | 35 | 35 |
| Unversioned SysV `dlsym("answer")` | 35 | 88 | edit refused, destination retained |

Every versioned source also has an independent negative `V2` lookup. Every successful edit produced `--print-needed` output `V2`. The driver distinguishes a lookup miss from a failure to load the shared library. The unversioned control removes the runtime tags but leaves a section describing version definitions. Both symbols still work in the source. The checked versioned spelling realization conservatively declined that source. [Separate unversioned caller](dlsym.c) · [Full results and binary hashes](results.json)

In the two-bucket SysV case, the source paths are `40→14` and `31→14`. The dependency value shares the word at `chain[40]`. Retargeting the dependency to index 31 changes the first path to `40→31→14`. Ordinals 14 and 31 both match the name and V1. The two versions of the shared object consequently return different function addresses. The candidate retained index 14 and wrote the requested dependency spelling there. In its output both offsets 14 and 31 resolve to the requested dependency `V2`. Switching only that word back to 31 reproduced 88 without changing the dependency name. The generated controls reproduce the independent reviewer's source bytes and include the case where both addresses are equal. [Replay and one-word intervention](route-check.py) · [SysV single-bucket construction](hash-collision.py)

The GNU fixture uses the printable symbol name `agmuAVEC`, whose GNU hash is 14. The selected chain value initially equals the dependency value 14. On the former output the corresponding chain value 31 no longer matches the hash. The retained symbol and version prefix has fifty entries in each file. [GNU name and hash construction](hash-gnu-collision.py)

The production correction `72a39286c29c109daf95d6dbef45a36f153e0dba` adapts the same `MappedVersym` traversal and `MappedRequirements.check` consumed by the public replacement. The observation for GNU comprises the bloom shift and words, bucket heads, lowest active ordinal and chain words through the largest reachable terminal. The SysV observation comprises the ordered heads and visited successor edges. Empty filters/heads yield one empty observation. Moving a table with these same values preserves this comparison. In GNU the compared interval can include gaps between active chains. In SysV two distinct orderings can select the same function, as the equal-address control illustrates. This is a sufficient retention policy for the acquired, initial page image. Other inputs to glibc resolution include version-definition names, visibility, scope, interposition and prior runtime writes.

To realize the rename, the existing spelling writer now uses the original linked VERDEF table, each selected definition name through its terminating NUL and corroborated mapped origins. The final checker reopens lookup routes for both runtime roles. The edit of the supported versioned fixture leaves the old shared hash word intact and writes `V2\0` into the original dependency spelling. The remaining bytes following that NUL are untouched. The implementation changes three existing production files by 88 inserted and 58 removed lines. The 189-job project build completed, and the [preceding thirteen source controls](prior-controls.json) were rerun against the new executable. The distinct unversioned refusal above keeps its unsupported realization visible.

## Reproduce

First follow the [parent replay](../README.md) to regenerate `safe2.so` and the versioned driver. For this new comparison, use a c7e8e234 executable for `OLD` and a 72a39286 executable for `CANDIDATE`. The guest sysroot is typically `$PREFIX/i686-linux-gnu`. Both output directories must be fresh.

```sh
python3 build-driver.py --prefix "$PREFIX" --out "$DRIVER_BUILD"
python3 route-check.py --src "$PARENT_OUTPUT" --sysroot "$GUEST_SYSROOT" \
  --qemu "$QEMU_I386" --old "$OLD" --candidate "$CANDIDATE" \
  --dlsym "$DRIVER_BUILD/dlsym" --out "$NEW_OUTPUT"
```
