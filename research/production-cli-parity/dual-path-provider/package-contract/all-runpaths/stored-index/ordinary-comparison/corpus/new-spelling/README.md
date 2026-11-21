# A literal relocation spelling on the original installed files

Across the [42 pinned original package files](../README.md), eight already contained the complete first-NUL spelling `$ORIGIN/../lib` at a common numeric index in both elected pools. All eight already used it as their active RPATH. No original had this spelling available solely as an unused string or suffix. Thus stored-index selection alone cannot produce a nonidentity edit to that spelling on any of these 42 sources.

| Original group | Files | Files with a path row | Common first-NUL spelling | Already active |
|---|---:|---:|---:|---:|
| Nix programs | 2 | 2 | 0 | 0 |
| Nix libraries and loader | 20 | 18 | 0 | 0 |
| Conda programs | 8 | 8 | 8 | 8 |
| Conda libraries | 12 | 12 | 0 | 0 |

The scan includes every backed byte below each elected pool's size as a possible start, including the interior of a longer string. It requires all 14 requested bytes followed by NUL and intersects numeric offsets from the linked and mapped pools. On these sources the two spans also coincide physically. The eight matching files had one match each. The inventory establishes spelling availability; constructor admission also needs an existing path row and compatible write/retention permissions. The two pathless Nix files independently fail the row condition.

## Two ordinary package files

The stored operation at f04c68c2f invokes `PackageRpath.Stored.construct` through its standalone `--apply SOURCE '$ORIGIN/../lib' DESTINATION`. The pinned 2b4b49d3 C++ executable receives `--force-rpath --set-rpath '$ORIGIN/../lib' --output DESTINATION SOURCE`. The selected 027b normal editor receives the same FORCE arguments as C++. All three start from the same unedited source with an existing destination sentinel and the same 14 literal bytes. The stored driver reopens both package roles after publication; the comparison independently re-elects linked, mapped and named roles on every successful output.

* **Nix Bash** originally had a 61-byte store RUNPATH at index 28076. The stored operation finished original acquisition and returned `no licensed common stored path index`, preserving the sentinel. Upstream and 027b produced byte-identical output with the requested RPATH at the same numeric index and original file offset 98436 without changing the 1,178,480-byte file size. It wrote the 14-byte spelling, a NUL, 46 ASCII X bytes, then the old terminal NUL. The original store spelling had appeared once in the file and was absent afterward. All three fresh readers retained the original ordered NEEDED names libdl.so.2, libc.so.6 and ld-linux-aarch64.so.1.
* **Conda OpenSSL** originally had the requested RPATH at index 35489. All three operations succeeded with byte-for-byte identity. The readers selected the original five ordered NEEDED names.

[Original and output SHA-256, exit status, raw old-coordinate windows and ordered decoded references](commands.json). The numeric tag, string index and spelling in hexadecimal are recorded for each enrolled string reference. The Bash result shows a concrete fitting overwrite already supported by both ordinary editors. The missing realization is in the certified stored-index operation. A successor could reuse the existing fitting assignment where the original shared-name and retained-read permissions allow it. These observations establish file-level behavior. The edited binaries were never executed, and this experiment makes no claim about a deployed provider directory or the safety of overwriting arbitrary shared spellings.

Run these commands in this directory on the recorded installation. The first uses Python only. The second uses the pinned Lean 4.29.1 SDK bin directory and verifies the selected and upstream executable digests before use. Outputs and generated verification tiers are temporary.

```sh
python3 -B check.py | cmp - inventory.json
python3 -B check.py --compare "$SDK_BIN" "$SELECTED_027B" "$UPSTREAM_2B4B" | cmp - commands.json
```
