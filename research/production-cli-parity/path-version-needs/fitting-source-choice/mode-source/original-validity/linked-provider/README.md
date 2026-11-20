# A different linked provider can be internally consistent

The split AArch64 DSO has two independently callable versioned imports. This control replaces an unallocated comment section with a real, disjoint SHT_STRTAB containing the provider name `libstapi.so` and both original version names. The numeric sh_link determines the section reader's pool. The effective DT_STRTAB still holds `libhiapi.so`. Both libraries' names here are byte strings; the original runtime provider and alternate test world come from the existing native fixture. [Construction and complete outputs](replay.py) · [Receipt](receipt.json)

| Original section links | Source version reader | f8 force-RPATH result | Alternate-world guest |
|---|---|---|---|
| VERNEED to .auxstr, DYNAMIC to .dynstr | Linked provider libstapi.so; linked NEEDED libhiapi.so | Publishes; retains the obsolete store key | 71/99 before, 35/99 after |
| VERNEED and DYNAMIC both to .auxstr | Linked provider and linked NEEDED both libstapi.so | Refuses with a compaction conflict and preserves sentinel | Original 71/99 |
| VERNEED to its own header | Pool kind is SHT_GNU_verneed; source version reader refuses | Preserves sentinel | Original 71/99 |

The valid string-table cases contain a revision-1 parent (`sh_info=1`), two auxiliaries (`vn_cnt=2`), GNU hashes 95058209/95058210 and local slots 3/2. The declared provider is distinct from the loaded DT_NEEDED. In the two-linked case the linked path is already the requested spelling. The original runtime path has that prefix followed by the obsolete store path. Preserving every old decoded provider therefore does not require identifying the two string pools.

A finite alternative for the refused two-linked source changes the existing runtime path's suffix and the two physical path tags. The resulting file passes the actual f8 elected-path checker, retains the source linked and runtime version demands and ordered relocation-selected imports, removes the single old hash, and calls the native functions with results 35 and 99. The normal f8 writer refuses this original. The control establishes feasibility on these source bytes and elected observations. The general original-source publication theorem remains open. [Actual reader](../../consumer-controls/ReadRoles.lean)

Reproduce with Python 3 on AArch64 Linux, the recorded split DSO, the exact f8 native executable, both native provider directories, and the coherent f8 Lean 4.29.1 product imports. Supply a fresh output directory. Private file paths and inode placement can differ.

```sh
python3 replay.py "$NEW_OUT" "$SPLIT_SOURCE" "$F8" "$PROVIDERS" "$ALTERNATE" "$LEAN" "$F8_IMPORTS"
```
