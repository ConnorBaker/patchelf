# A later LOAD replaces the file page containing an operative cache

Production Lean 62f0da2 sets the requester's RUNPATH to store B. Its actual ClassView.runtimeCacheNotes returns zero on both source and output. On AArch64 Linux with 4 KiB pages, the proposed Nixpkgs glibc 2.42 loader nevertheless uses the cached A provider and returns 35. Ordinary search in B returns 88. Upstream C 2b4b49d has the same stale result. Both tools print the requested B path. This synthetic native DSO uses two real local providers of the same SONAME. [Calls and assertions](replay.py) · [Hashes, actual paths, values and LD_DEBUG hits](results.json)

An earlier read-only LOAD nominally backs all 212 bytes of the NOTE at virtual address 0x36000 from file offset 0x16000. That window is zero. A subsequent read-only LOAD begins outside the NOTE at virtual address 0x36100, spans one byte, and has file offset 0x26100. Its page mapping replaces the virtual page. The bytes for the NOTE now start at file offset 0x26000 and contain the original cache. A file-only section with an unrelated name retains that physical copy. All LOAD addresses and offsets are congruent modulo 64 KiB. The two LOADs have disjoint nominal memory ranges. [Generator](page.py) · [Compiled Lean probe](Probe.lean)

| Later LOAD geometry | Actual 4 KiB provider after setting B | 16/64 KiB mapping projection |
|---|---|---|
| 0x36100 from 0x26100 | A, 35, logged cache hits | A note visible |
| 0x36100 from 0x16100 | B, 88, ordinary search | No note |
| 0x37000 from 0x27000 | B, 88, ordinary search | A note visible |

The latter page sizes were evaluated arithmetically on the same files. Only 4 KiB was executed. The failing case and same-affine control differ by one program-header offset. These are DSO mappings performed by glibc on Linux. The kernel's main-executable mapping has a separate interpretation. [Three geometry controls and both writers](results.json)

## From nominal origins to consumed bytes

The proposed loader elects a NOTE by nominal memory containment and dereferences its relocated virtual address. Glibc forms LOAD commands in program order using the runtime page size, rounding virtual and file starts down and each file end up. Later MAP_FIXED calls can replace earlier bytes across a page. BSS tail zeroing and anonymous BSS mappings also affect the observation. [Cache reader](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch#L31-L68) · [LOAD coordinates](https://github.com/bminor/glibc/blob/glibc-2.42/elf/dl-load.c#L1136-L1157) · [File mappings and BSS](https://github.com/bminor/glibc/blob/glibc-2.42/elf/dl-map-segments.h#L124-L191)

For an admitted DSO, page size and observation phase, associate each virtual byte with its current file origin, zero, or inaccessible status. Apply the per-LOAD operations in order. A sufficient condition for the nominal parser is that every byte of each elected NOTE is readable and has the parser's claimed file origin at consumption. This permits multiple overlapping mappings with the same origin. Intervening writes and permission changes on queried bytes require accounting. Check the program headers used by the loader and the condition on both source and planned edited geometry, for each supported target page size. A conservative check for the mapping phase requires readable, file-backed nominal ownership with page-congruent coordinates, and excludes later conflicting rounded file or zero-fill mappings on the queried span. Earlier overlap preceding a complete owner need not matter. These are proposed sufficient conditions. The tested implementation and native controls do not constitute a Lean proof of the system loader.

## Reproduction

Use the cache-provider-identity replay at commit a7102fc to build the local world. Its result directory supplies the hidden requester, app and two stores in result.json. Use the pinned patched loader and matching libc, production 62f0da2 and SDK 4.29.1. The replay uses a separate temporary directory.

```sh
python3 replay.py --world "$WORLD" --cli "$CLI" --upstream "$C_PATCHELF" --loader "$LOADER" --libc "$LIBC_DIR" --lean-project "$LEAN_PROJECT" --lake "$LAKE" --out "$OUT"
```
