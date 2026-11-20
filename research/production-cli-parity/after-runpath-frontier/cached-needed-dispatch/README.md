# Cache invalidation on stored NEEDED replacement

A version-owner substitution can invalidate a real resolution-cache note even when the requested name is a suffix of the original one. Here the replacement is `libalpha.so` → `alpha.so`. Both section-linked and runtime owner observations are enforced by production. [Production request](../../../../lean/Patchelf/Elf/NeededReplacement.lean), [fixture producer and native worlds](../production-needed-controls/README.md)

`CacheRoom.drops` proves that source metadata suffices for the actual production remover to return bytes and a program-index map. Its elected cache is a nonzero section other than the names table. Its own byte extent and both ELF tables fit the source, both symbol table kinds have whole records, and the profile excludes GROUP and extended symbol-index sections. These last conditions are sufficient. [Source predicate and proof](CacheRoom.lean), [actual remover](../../../../lean/Patchelf/Elf/ResolutionCache.lean)

`CacheRoom.elected` normalizes actual replacement-only `flagRunActions` from an original parsed source with empty retained program reads, default history, a selected request and true invalidation. The source produces the removed bytes; the public continuation parses them, applies the original request to the resulting current state, and checks retained edits when called for. A parse error stays visible in this equation. `elected_actions` also covers the opposite invalidation bit and arbitrary starting history. [Whole dispatch](Elected.lean), [cache stage](CachedFlag.lean), [production flag ordering](../../../../lean/Patchelf/CLI/Flags.lean)

The registered executable (133,200 bytes) has an original data-bearing hole at [68254,131072). This range stays free and byte-identical in the actual output. A second native executable links the same two-provider source with `.interp` at 0x1000, uses the production cache builder, then GNU strip --strip-debug. Its complete 135,728-byte body has zero data-bearing holes and admits the ordinary trailer shortcut. For both, the proof-producing source-room checker succeeds, the 84-byte note is scrubbed, and the actual stored result, request application, trailer and normal public output agree. The source in its original provider world and output in its suffix provider world both exit 0. GNU stripping the first cached source instead produces a loader assertion. [Exact inputs, outputs and errors](receipt.json), [witness and observations](CacheWitness.lean)

A malformed source that redirects the note extent into ELF identification still passes this source room. Its actual cache removal succeeds and the postdrop parser reports badMagic. This bounds the theorem. On the genuine second input, dropping the note changes 102 bytes before NEEDED substitution: 3 ELF-header bytes, 6 PHT bytes, 26 SHT bytes, 65 note bytes and 2 bytes inside static symbols. Section 24 disappears, SYMTAB's string link changes from 26 to 25 and shstrndx from 27 to 26. The earlier sparse replacement validator requires unchanged metadata at all three tables; its condition fails here. Proving a useful cached full publication requires a wire theorem for the new row ordinals and symbol owners, and transport of the source dependency/auxiliary sites to that model. The four leaves here are additional research cost; they retire zero production code.

## Replay

Use a little-endian AArch64 GNU/Linux host, GCC, GNU strip and the registered fixture generator. `LEAN` is the Lean 4.29.1 executable. `LEAN_PATH` contains the matching production Lake build library and its Cli package library. Production sources at ed73436 are identical under lean/ to 1fc1742. The script builds all four additive proof leaves afresh.

```sh
./build.sh "$work/proofs"
python3 cache-cases.py --fixture "$work/fixture" --writer "$writer" \
  --output "$work/cases" --lean "$LEAN" --imports "$work/proofs"
```

The generator in the linked controls package supplies `fixture/cached`, the C source and the provider worlds. The results concern name and cache-note operations in those worlds. They do not establish a cache-loader guarantee on other worlds.
