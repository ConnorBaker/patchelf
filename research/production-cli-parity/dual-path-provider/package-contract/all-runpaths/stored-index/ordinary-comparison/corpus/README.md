# Installed path rows and string-pool ownership

The ninth ordinary-comparison discriminator was absent in this bounded sample of 42 distinct installed AArch64 ELF files. It requires an earlier active RUNPATH and a later RPATH, with the linked reader's earlier spelling differing while the named/runtime active spelling and both final spellings agree. None of the sampled files even had two active path rows. Separately, none had different file origins or extents for the section-linked, runtime-mapped and section-named dynamic string pools.

| Installed source | Unique files | Package roles | Active paths in the runtime table | Duplicate paths in any role | Distinct pool origins |
|---|---:|---|---|---:|---:|
| Nix | 22 | 2 programs, 19 libraries, 1 loader | 20 singleton RUNPATH, 2 absent | 0 | 0 |
| Conda | 20 | 8 programs, 12 libraries | 20 singleton RPATH | 0 | 0 |

All 42 were ET_DYN. Program/library classification uses the installed file's role. For example, glibc's libc.so.6 has its own PT_INTERP and is counted as a library. In all 42 files the uniquely selected SHT_DYNAMIC, PT_DYNAMIC, and section named .dynamic began at the same file offset. The observer stops at the first DT_NULL independently in each table. It obtains the linked pool through sh_link, the mapped pool through DT_STRTAB, DT_STRSZ and a unique file-backed LOAD origin, and the named pool through the section-name directory. The manifest records offsets and spans in linked, mapped, named order, the ordered path tags, and SHA-256 of the active and final first-NUL spelling in each role. It has a separate Boolean for differing extents. This nominal, file-backed inventory gives no incidence estimate for other installations, page-overlaid inputs, or binaries edited downstream.

## Source selection

The Nix sample begins with the previously hash-verified installed nix executable, its libnixstore, and Bash. It adds direct dependency names of the first two from their archived originals, choosing the first existing file in the recorded search path. It resolves symlinks, excludes six repeated real paths, and checks content uniqueness. It does not enumerate the store. The two pathless files were libc.so.6 and ld-linux-aarch64.so.1. The original Nix sources and provider data are documented in [the installed Nix comparison](../../../../../../installed-nix-version-needs/README.md).

The available Conda registration was the handheld prefix under ~/.mamba/envs. Three other paths listed in ~/.conda/environments.txt were absent. The sample uses the fixed list of package-owned executable and library paths in observe.py. All 20 match their recorded sha256_in_prefix. Five installed digests differ from the archive's sha256 (libcrypto, Python, libpython, libtcl and libuuid). The distributed and installed digests are recorded separately. These files are unedited inputs to this experiment, including any transformations recorded by the installer. No cache downloads or package installs were used. The Nix and Conda samples have deliberately different selection rules.

## Direct request

The application control uses the actual stored-index replay and standalone Apply driver pinned by the surrounding research checkout. Apply calls PackageRpath.Stored.construct with its default empty optional span list and reopens both the linked and runtime roles on success. It requests the exact original text from readelf, except that the pathless control explicitly requests the empty spelling. Only disposable destinations are written. See [the three source and destination records](application.json).

| Original | Requested RPATH | Actual result |
|---|---|---|
| Nix nix-pgo | Full original RUNPATH string | Success. Byte 4,047,296 alone changed, converting tag 29 to 15. |
| Conda OpenSSL | Literal `$ORIGIN/../lib`, already RPATH | Success. The whole output matched the original SHA-256. |
| Nix libc.so.6 | Empty spelling, no original path row | Refused with `no original path row`. The existing destination sentinel survived. |

The libc control passed original acquisition and stopped when `Stored.construct` required a final path row, before building a geometry plan or searching for an index. All three passed the inventory's table/pool checks. No additional packages were admitted by inference, and no loader test or ordinary editor was run in this sample.

Run the following from this directory with these installed package files and the pinned Lean 4.29.1 SDK bin directory. The inventory needs only Python and local package metadata. Direct application also uses readelf and the existing standalone verification runner.

```sh
python3 -B observe.py | cmp - manifest.json
python3 -B apply.py "$SDK_BIN" | cmp - application.json
```
