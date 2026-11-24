# Later operations after a changed, initially present RUNPATH

Eight requests compare the delete-only candidate 0980d31c, the checked dd088e7d and compact 31224882 on installed Nix libpng 1.6.59. Six cross changed SHRINK or REMOVE with first cache BUILD, clearing the version of png_access_version_number, and renaming that symbol to private_png_version. Two start with identical copies of the upstream-cache-bearing package and combine each path edit with BUILD. The receipt also covers selected 889928b7, joined b4dd2eef and upstream 3c651955.

All three path-only candidates agreed across all eight requests, including exact output bytes, stdout and stderr. Seven published. Each successful changed SHRINK ended with one DT_RUNPATH naming the glibc directory, while REMOVE left both path tags absent. The named DYNAMIC section and the PT_DYNAMIC reached by the program headers agreed on every tagged value. CLEAR changed the symbol version ordinal from 2 to 1; the original function continued to return 10659. On RENAME, the private function returned 10659, and the old symbol was gone. Every published package decoded pixel 112233ff using the system inflate.

The late operations left the enrolled physical pool equal to the path-only result for SHRINK and equal to the original for REMOVE. The version word belonged to a separate section. Renaming moved the active name pool while retaining its old bytes; the resulting path entry still resolved correctly through both directories. The three path-only candidates also agreed on refusing the late BUILD when the erased cache had left a nonzero .shstrtab address. These observed source and output layouts supply no present-path case that separates the three admission checks. [Original path-only cases](../README.md) · [Raw late observations](observed.json.gz)

## One invocation on the upstream-cached Nix package

| Flagged compound | Selected 1621 | Path-only candidates | Joined | Upstream |
| --- | --- | --- | --- | --- |
| Restricted SHRINK, BUILD | refused after original path print | refused after original path and four dependency prints | published one cache | published one cache |
| REMOVE, BUILD | refused after original path print | published path and note removal with warning | published path and note removal with warning | published path and note removal with warning |

Joined SHRINK + BUILD emitted SHA-256 84cad16e5c53527d35047bf4c021ca871d0e9838b1d4bf9d0f5c67da5959f1b4. At the original 6,326-byte dynamic string pool it kept the full post-SHRINK bytes. Among the 30 original section rows, only the invalidated cache row at index 27 changed. The rebuilt note appeared at index 30, and .shstrtab stayed at index 29. Its 273 original bytes survived in the file and in the loader mapping at the original address. Both the named and mapped readers returned the rebuilt three-entry descriptor. Upstream elected the cache at index 28 in this single command. This differs from two separate upstream publications that erase and then rebuild. [Independent cache layout check](../cached-source/README.md)

For both compounds, putting private Nix zlib 1.3.1 on LD_LIBRARY_PATH made glibc bind inflate to that library. Withdrawing its alias switched the binding to Ubuntu zlib 1.3. Fresh processes decoded the same pixel and read the same descriptor at both steps after SHRINK. After REMOVE they found no cache. The replay ran twice with byte-identical receipts.

The archived maintained regression reuses the existing source-built GNU program, providers and named/PT_NOTE observer. After upstream first BUILD and Lean SHRINK, a later Lean BUILD must preserve all original section rows, the file bytes of the section-name table and its existing cache-name spelling. The targeted resolution_note.check passed on the joined executable. The path-only checked candidate refused the late BUILD. [Maintained test patch](test.patch) · [Replay](replay.py)
