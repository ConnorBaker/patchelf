# A package can select a different initialization array

Three runnable AArch64 shared objects contain the same code and four arrays of function pointers. They differ only in the value of `DT_INIT_ARRAY`. In a fresh glibc 2.39 process, the reader records one integer after `dlopen` and another after `dlclose`. The direct initializer appends 1. The two functions in the selected array append 1 and 2, in the order in which the loader calls them. The finalizer result is 212 for all three originals and all twelve edits. [Fixture](../consumer.c) · [Process observer](../observe.py) · [gABI initialization and termination](https://gabi.xinuos.com/elf/08-dynamic.html#initialization-and-termination-functions).

| Array selected by the original | Original initialization | Short edit, both editors | Growing edit, upstream master | Growing edit, selected Lean |
| --- | ---: | ---: | ---: | ---: |
| Named `.init_array` at `0x1fe30` | 112 | 112 | 112 | 112 |
| Equivalent array at `0x1fe50` | 112 | 112 | 112 | 112 |
| Reversed array at `0x1fe60` | 121 | 121 | 112 | 121 |

All twelve ordinary commands return success, emit the requested forced RPATH and preserve the original file. The short spelling is `$ORIGIN/lib`. The long spelling is `$ORIGIN/` followed by 256 copies of `v`. With the long spelling, upstream writes the same complete file on all three inputs. Its rewrite sets the dynamic pointer to the address of the section named `.init_array`. This preserves the second input’s initialization and changes the third’s. Lean preserves each original observation on both spellings. Upstream’s own custom-init test checks the numeric direct `DT_INIT` address. [All byte digests and pointer values](results.json) · [Upstream rewrite](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1434-L1453) · [Upstream test](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/preserve-init.sh).

A path-only request that retains this package behavior constrains the ordered calls read from the relocated image. A change in array address can satisfy the observation. Equal path text can coexist with a changed call order. In the companion stripped-library experiment, preserving the raw relocation rows even permits a changed array with no corresponding writes to its slots. These experiments observe the two integers for this library and loader. Equal target addresses alone would require assumptions on code, bindings and process state to imply equal effects for other libraries. [Moved-array experiment and repairs](../README.md) · [glibc initialization](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-init.c) · [glibc finalization](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-call_fini.c).

Run from this directory on the pinned AArch64 toolchain with the uncompressed selected and upstream executables. The script builds the original in a temporary directory, checks all three binary identities, edits physically separate files, and launches 15 isolated load/unload processes. The result can be compared byte for byte with the retained JSON.

```sh
python3 -IS replay.py --selected "$SELECTED" --upstream "$UPSTREAM" | cmp - results.json
```

For the candidate `78a56f803`, pass `--checked-chooser` and set `SELECTED` to its normal binary. A separate run from freshly compiled originals reproduced the same JSON, including all twelve file digests. On the companion stripped layout its normal output also retained `112,212` (SHA-256 `1e2cbb8be80ac5fb3827e58c2a1486852a6268d3ddf80810305af906498ac766`). Its mapped and public acceptance routines still returned the supplied upstream result (`53faf290…`) which faults during loading. [Native identity and full command comparison](../../../../../../product-suite/checked-chooser-78a56f80/README.md).


## Structural validity and the observed calls

On executable `599b3eb9f`, the ordinary short edit passes declared-section validation and retains the observed calls. Changing only the 45-byte `.comment` section’s declared offset from 65,536 to 824 places it over the start of `.text`. Both files still load and return `112,212`. The validator rejects the changed file. The fresh mapped check, occurrence check, policy, relocation, object and version checks all pass, and both publication routines return those supplied bytes. Validity therefore needs its own proof even when the requested package observations agree. The ordinary command emitted the valid file. [Reproducer with exact binary and output checks](declared-overlap.py).

```sh
python3 -IS declared-overlap.py "$NATIVE_599" "$SDK/bin/lean" "$FLAGS_PREFIX:$CLI_PREFIX"
```
