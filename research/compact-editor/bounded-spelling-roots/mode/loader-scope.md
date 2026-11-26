# Which requester supplies the path to the grandchild?

The main executable needs `libmiddle-path.so`. That library needs `libleaf-path.so`. GNU ld links the main executable with RPATH `$ORIGIN/A`. Both libraries reside in `A`. Each process starts in `/` with a clean environment. Changing the parent's sole path tag from 15 to 29 preserves its printed path and changes startup. [Native replay](loader-scope.py)

| Middle library | Original parent with RPATH | Selected Lean SET with RUNPATH | Upstream SET with RUNPATH |
| --- | ---: | ---: | ---: |
| No path tag | 31 | 127, leaf missing | 127, leaf missing |
| RUNPATH `$ORIGIN` | 31 | 31 | 31 |

The two edited parent files are identical. On AArch64 with GNU ld 2.42 only byte 64928 changes. Relocating the package leaves the first row intact. The second row changes only which middle library is installed. Its new build has the same source and SONAME, with a linker-declared RUNPATH. The parent and leaf files stay identical between these measurements. [Command and checks](loader-scope.py)

In glibc 2.39, a requester without RUNPATH can search RPATH up its loader chain. The RUNPATH lookup uses the immediate requester. Once the main executable finds the middle object, that object is the requester for the leaf. Path mode and path bytes therefore denote a search in the context of a particular dependency edge. The earlier experiment already showed the 31/127 distinction with injected relative path tags and a fallback in the environment. This experiment tests a linker-declared origin-relative path and changes the immediate requester’s own search. [glibc 2.39 ancestor RPATH search](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-load.c#L2028-L2063) · [Immediate requester RUNPATH](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/elf/dl-load.c#L2086-L2093) · [Earlier test](../../../../theory/tests/path_policy.py)

Run `python3 -B research/compact-editor/bounded-spelling-roots/mode/loader-scope.py` from the repository root after building `patchelf-theory`. The replay builds upstream at `2b4b49d36b62690860414dd127f567be4f1f3208` and deletes its temporary build and linked package. The measured SHA-256 digests were `5c3fbedff6821a0ae3a65a066165acd1902668030eba26da431a01c657b87671` for Lean and `dbf608024211f36cac9ec246016cc39ad28be06c872728e4062ae8eee95101e7` for upstream.
