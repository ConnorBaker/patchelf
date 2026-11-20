# Exported symbol versions after dependency replacement

The selected 10e41b0d command and the experimental aa769002 spelling command both return success while changing which version of an exported function is available. A separate i386 program opens the shared library and asks glibc for `answer` at each of two versions. The function returns 35 and the driver returns 92 on a failed lookup. The DSO has no relocation naming the function. Its dynamic symbol and SysV count declarations cover two entries while the live export is ordinal 3. The same physical word encodes a dependency name and that ordinal's symbol-version index. Both dependency filenames in the test resolve to byte-identical libraries.

| Source intervention | Source V1 / V2 | Edited V1 / V2 |
|---|---|---|
| Shared word, counts 2, GNU hash selected | 35 / 92 | 92 / 35 |
| Separate version table, counts 2 | 35 / 92 | 35 / 92 |
| Shared word, counts 4 | 35 / 92 | 35 / 92 |
| Shared word, counts 2, only SysV hash selected | 35 / 92 | 92 / 35 |
| As above, additionally zero the SysV buckets | 92 / 92 | 92 / 92 |

Root reissued both edits on all five sources and queried both versions on the original and emitted DSO. Replacing the GNU hash tag with BIND_NOW leaves SysV symbol lookup active on this relocation-free DSO. Only the additional zero-bucket intervention makes both exports disappear before editing. glibc 2.39 follows the SysV bucket and successive chain indices until zero, and reads the version halfword of each matching symbol. This explains why the declared chain count by itself cannot bound external queries in this loader profile. ELF declaration consistency and the actual behavior of an admitted file are separate obligations. A transformation may instead refuse a source outside a specified profile. [glibc hash lookup](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L372-L429) · [glibc version matching](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-lookup.c#L86-L112)

[Original crossed results](first-results.json) · [Portable 10e replay](10e.json) · [Driver and pinned input files](world.tar.gz) · [Replay program](replay.py). Supply the editor, qemu-i386 and glibc i386 sysroot as its three positional arguments. The supplied emitter hashes and actual calls apply to these files and query context. Broader export semantics, GNU/SysV chain traversal proofs and acceptance on corrected sources remain open.

The same suite reference C executable (SHA-256 8fe26348404fa4c861580c5c1deae7cf6e28b873f126b70a3103c204c1b97c3d) accepted all five edits. On the shared-word GNU and SysV-only sources, both version lookups then failed. With four declared entries both still failed after the C edit; the selected Lean edit preserved the original lookup on that control. With disjoint version storage both tools preserved it. Matching the reference tool's command exit or output cannot specify the requested retained export. [C lookup and output hashes](upstream.json)

The isolated 0fc303b8 command reads the selected GNU or SysV hash table to bound the live version-symbol reads. Root replayed all five inputs with its frozen normal binary. All five edits succeeded, both external lookups retained their original results in every case, and all original files stayed intact. Every positive lookup invoked the same constant-returning export. These results establish the five concrete observations; general denotational preservation remains open. [Corrected executable, emitted-file hashes and query results](0fc303b8.json)
