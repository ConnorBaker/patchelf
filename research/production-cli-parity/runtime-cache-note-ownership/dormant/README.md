# Reactivating an existing cache note

The same bounded descriptor bytes have two different loader interpretations when the elected PT_NOTE changes from an empty memory extent to its full extent. On the AArch64 two-provider fixture, both files resolve the same libraries and call A/libalias.so, which returns 35. The proposed glibc trace distinguishes the two cases. Before reactivation there are no cache hits. After reactivation it uses the exact cached paths for both libalias.so and libmark.so. [Input generation and file observations](replay.py), [native result](bb34aac.json), [provider-world recipe](../../cache-provider-identity/README.md).

On both the source derived from case 59 and the real provider DSO, the ordinary build command at bb34aac restores the original active file byte for byte. The memory extents become 128 and 212 bytes respectively. Repeating the command yields the same bytes. On these same dormant inputs, both 74ceefd and the pinned upstream C executable return success while preserving a zero memory extent. [Candidate](bb34aac.json), [previous Lean](74ceefd.json), [upstream](upstream.json).

Seven controls are outside the implemented reactivation profile. An obsolete descriptor, an empty serialized descriptor, and a request producing no cache are refused. Four separate ownership variants borrow a byte through another section, borrow an interior span through a distinct program header, place a different PT_NOTE entirely inside the original note, or declare two candidate dormant NOTE segments. Every refusal preserves the input and an existing destination sentinel. The overlap cases establish the behavior of this sufficient ownership policy. [Exact byte mutations and results](replay.py), [diagnostics](bb34aac.json).

Run on AArch64 with the source cache from case 59, and the cached requester and app from the provider-world generator. Specify the proposed loader and its matching libc directory. Omit --fixed to record the earlier behavior.

```sh
python3 replay.py --cli "$CLI" --seed "$CASE59_CACHE" --cached "$WORLD/cached" \
  --app "$WORLD/app" --loader "$LOADER" --libc-dir "$LIBC_DIR" --fixed
```

### Virtual aliases on 9ce3c97

The nine controls were repeated on 9ce3c97. Two further non-Nix NOTE records separate the file offset in the program header from what its virtual address causes the loader to read. The first overlaps four bytes at the end of the cache body. Activating the cache preserves that NOTE's 111-byte vendor name, type and four-byte descriptor. The second maps its descriptor over the memory-size field the writer proposes to change. In this world changing the single field changes an elected descriptor, and the builder refuses with the destination intact. [Nine-case replay](9ce3c97.json), [source geometry and checks](virtual.py), [both virtual aliases](virtual-9ce.json).

An actual subsequent RUNPATH edit on the first output exposes a separate removal failure. Native code correctly reports provider B and returns 88. Re-electing the surviving PT_NOTE from the output's own program table and mapping its virtual address through its own PT_LOAD reveals a zero header. Before that edit the same observer returned type 0x67123456, 111 name bytes and a four-byte descriptor. Successful activation and correct provider selection therefore leave an independent retained-note obligation on removal. [Target program row, independent NOTE interpretation, and native observation](virtual-9ce.json).
