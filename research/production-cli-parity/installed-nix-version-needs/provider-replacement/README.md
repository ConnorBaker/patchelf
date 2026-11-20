# An actual version provider replacement

The ordinary `--replace-needed libstdc++.so.6 libselected-cxx-provider.so.6` command succeeded on the installed Nix executable. Upstream, Lean c49d2ae8 and the dd6a856f native executable changed the relevant DT_NEEDED and the first VERNEED provider name. In the 448-byte version-needs table at file offset 71396, only bytes 4, 5 and 6 changed. All four parent records and all 24 auxiliary demands had the desired meanings in both the linked and runtime reads. [Verified bytes and output identities](verified.json)

The new name referred to a symlink to the installed C++ library. Glibc checked all 16 version names requested from that library against the new alias, initialized it and ran Nix's offline dummy-store query successfully. This observation exercises a provider-name change on an installed file. The preceding RUNPATH experiment exercised the serializer while retaining all provider names. [c49d2ae8 and upstream](installed.json.gz) · [dd6a856f and upstream](installed-dd6a.json.gz) · [RUNPATH experiment](../README.md)

On a smaller GNU-linked AArch64 DSO, the matching provider is the **second** parent. Its two exported functions require ONE and TWO, and a third function requires OTHER from an unrelated provider. The original call returns 17. After changing the dependency to the alternate provider, the call returns 37 under lazy and eager binding. Independently linked copies either include the target spelling as an exported symbol or omit it. A second physical layout moves both parent records ahead of all three auxiliaries while preserving their logical order. Eight changed requests and four missing-old-name requests passed on each editor. All 13 Lean outputs across the small and installed inputs were byte-identical between c49d2ae8 and dd6a856f. [c49d2ae8](c49.json.gz) · [dd6a856f](dd6a.json.gz) · [upstream](cpp.json.gz)

The bounds-checked Python reader elects SHT_GNU_verneed with its linked string table independently from the PT_DYNAMIC tags, PT_LOAD backing and DT_STRSZ. For the same elected geometry the Lean reader calls the production `Decode.decodeVerneedChain` and `StringTable.lookup`. Each original, desired and emitted reading includes parent version, provider spelling and ordered auxiliary hash, flags, version index and name. The desired reading applies the substitution to original provider names. These finite checks establish observed results for these commands. The dd6a856f claim binds the native executable SHA-256 in the receipt and the separately compiled observer. [Lean observer](Demands.lean) · [independent election](observe.py)

## Replay

Use native AArch64 Linux, GNU as and ld, glibc, Python 3 and Lean 4.29.1. The original Nix executable and the alternate provider's backing library must exist at the paths in the installed experiment. For the selected editor, set LEAN_PATH to its linked production and Cli library directories. The upstream control uses the same observer as the c49d2ae8 replay. Each output directory must be new.

```sh
nixfile=/nix/store/ps20z0si9yp6zyk8101hp6mvhz2zfmip-nix-pgo-2.36.0pre20261113_602cd88/bin/nix
provider=/nix/store/nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb-gcc-16.2.0-lib/lib/libstdc++.so.6
export LEAN_PATH="$C49_IMPORTS"
python3 replay.py "$LEAN" "$C49" "$WORK/c49"
python3 replay.py "$LEAN" "$CPP" "$WORK/cpp"
python3 installed.py "$LEAN" "$nixfile" "$provider" "$CPP" "$C49" "$WORK/installed"
export LEAN_PATH="$DD6A_IMPORTS"
python3 replay.py "$LEAN" "$DD6A" "$WORK/dd6a"
python3 installed.py "$LEAN" "$nixfile" "$provider" "$CPP" "$DD6A" "$WORK/installed-dd6a"
python3 verify.py "$nixfile" "$WORK/c49" "$WORK/dd6a" "$WORK/cpp" "$WORK/installed" "$WORK/installed-dd6a" "$WORK/verified.json"
cmp verified.json "$WORK/verified.json"
```
