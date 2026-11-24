# Search-path kind and cache lifetime

A GNU-linked shared object imports one symbol from a library available in two directories. Its original RPATH selects the function returning 37. The fresh process sets LD_LIBRARY_PATH to the other directory, where the function returns 71. The client calls that function and reads the object's PT_NOTE records through dl_iterate_phdr. A named-section read independently checks whether the file advertises the cache. The public printer runs before each mutation. The driver sets a fixed mtime before invoking the in-place editor. [Code and assertions](replay.py)

| Original and kept-section request | Named path tags after upstream command | Mapped cache | Running provider | mtime |
| --- | --- | --- | ---: | --- |
| Cached RPATH, SHRINK plus REMOVE plus SET ignored | RUNPATH | Same descriptor | 71 | Changed |
| Same original, forced-RPATH SHRINK | RPATH | Same descriptor | 37 | Retained |
| Cached pathless control, REMOVE plus SET ignored | None | Absent | 71 | Changed |
| Same control, SHRINK plus REMOVE | None | Absent | 71 | Changed |
| Pathless control without cache, REMOVE | None | Absent | 71 | Retained |

The first row leaves the spelling and precise descriptor bytes intact. Changing the **kind** of path changes whether the loader gives the environment precedence. For the pathless controls only, the driver removed the one RPATH record from private copies of the GNU-built table. An upstream BUILD normally declines to mint a descriptor for a pathless input. The cached pathless control starts with the real mapped record. CPP erases it when asked to REMOVE or SHRINK, even though the path printer produces only a newline. [Upstream path operation and tag conversion](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1858-L1908) · [Cache inputs](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2396-L2421)

Both selected Lean releases preserve the original bytes and mtime on the three changed requests, returning status 1 after printing the original path. Both research candidates match upstream on status, stdout, mtime, emitted tags, mapped descriptor and the running provider on all five commands. The guarded-check version was independently replayed on 78b0b97fa / 750562f5 and 1621f48b8 / dd088e7d. Run the script with absolute TESTS_DIRECTORY, EMPTY_WORK_DIRECTORY, CPP, reference=CPP, selected=LEAN and candidate=TRIAL arguments. [78b0 observations](results.json.gz) · [1621 observations](rebound.json.gz)
