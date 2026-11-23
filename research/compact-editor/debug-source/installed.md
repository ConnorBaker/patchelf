# Installed Ubuntu AArch64 zstd and zlib

Both original Ubuntu shared libraries qualify for the changed-file DEBUG source theorem. The qualification reads the original numeric table and the permissions for the new debugger slot. The certified output has one new `(21,0)` followed by the 28 original entries, including DT_NULL. A separate invocation of the compact file CLI emitted identical complete files in each case. The initial check used Dynamic source `18728ec17cce37a42e67e7dd666087c0bc5a0d4bfd5eca316f0d8fc537ab7421` and executable `0339f07d8b2be6bb12ca86681222bc1e304a9fd3e68c01bf0f7e92d4b734cc3e`. An independent recompile and repeat on the shared record reader at `180ed9b8b5a6527217601eea9a3f1c13ed440940`, native SHA-256 `8a138ee659df3dda9c81603d49f6b13427ebbed90801188f9fae8409a9f3038a`, produced the same two source qualifications and complete output hashes. [Source witness](Case.lean) · [Full input and output hashes](installed.py)

| Installed DSO | Original SHA-256 prefix | Qualified and ordinary result |
|---|---|---|
| libzstd.so.1.5.5 | `fe726238b170` | `a2a240c71166` |
| libz.so.1.3 | `52a1d5c0cbff` | `a7a8f32d4b18` |

Run the installed check from the research checkout after building the editor and its proof module on the same source revision, with the pinned Lean executable on PATH. The driver copies the package inputs into a temporary directory and prints the interface and native hashes used. The certified result here concerns the initialized file-level numeric prefix. Process startup and behavior after the dynamic loader changes the slot require independent observations. [Public source theorem](../../../editor/Editor/DynamicPrefixProof.lean)

```sh
(cd editor && lake build patchelf Editor.DynamicPrefixProof)
python3 research/compact-editor/debug-source/installed.py \
    --lib editor/.lake/build/lib/lean --editor editor/.lake/build/bin/patchelf
```
