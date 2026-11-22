# ADD reads one old spelling before interpreting SET

For a plain, unforced `--add-rpath arg` on a readable ordinary AArch64 DSO, the operand accepted by upstream's SET interpreter is

```text
old = last RUNPATH, else last RPATH, else empty
wanted = if old is empty then arg else old ++ ":" ++ arg
```

A present empty RUNPATH outranks a nonempty RPATH. No colon normalization, deduplication, or splitting occurs. This equation selects the requested **bytes**. Selecting which old row values and tags to change still requires the SET operation on the original occurrences. On the two-RUNPATH input the earlier row survives. On the two-RPATH input the later row becomes RUNPATH. On the mixed input both last rows receive the same grown spelling. With an old trailing colon and a new leading colon, the three adjacent colons all survive. Adding the empty string to a nonempty path appends a colon. With no path on our uncached DSO, an empty operand leaves the file pathless. [Executable equation and results](replay.py) · [Earlier byte-level contract](../../byte-operands/README.md)

Upstream `2b4b49d36` reads **named** `.dynamic` and **named** `.dynstr`, stops at the first DT_NULL and saves the last pointers to each tag. In `rpAdd` it calls `appendRPath` and continues in the same code as `rpSet`, including the equality shortcut, cache handling and the source-ownership check. All eleven paired cases of ADD and the corresponding literal SET produced byte-identical outputs in C++. On selected Lean `92d3438f4`, native `flagRunActions` instead acquires `Run.dynStrings` by tag from the decoded unique SHT_DYNAMIC and the **named** `.dynstr`, takes the last RUNPATH or last RPATH, and computes that same `appendPathComponent`. Its ADD branch uses `flagReplacePathBytes`. The SET-specific occurrence-placement and final-check paths are gated on a SET. Foreign/class routing also has a separate original reader. This comparison covers ordinary native AArch64, with no cache, no forced conversion flag and literal operands. [Upstream append and selector](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1809-L1957) · [Previous selected compiler receipt](../../../denotation/page-tail/soname/mixed/ordered-cuts/normal-native-92d3438f4/README.md)

## One public operation where sharing the derived operand matters

The GNU-linked library calls `answer()` through NEEDED `libpkgdep.so`, present next to the library. Its RUNPATH is `$ORIGIN`. Adding SONAME `$ORIGIN:x` makes the full requested bytes available at index 27, independently of the old path at index 37. The ordinary compiler original has one pool. The paired partitioned inputs reuse the archived generator: a separate named STRTAB is linked by the DYNAMIC section's `sh_link`, while DT_STRTAB continues to address `.dynstr`. Both the originals and published split-pool outputs pass selected `validate`. [Original two-pool construction](../../dual-path-provider/package-contract/all-runpaths/independent-readers/fixture.py)

| Source | Original linked / loaded path | Selected ADD x | Selected SET of the derived bytes |
|---|---|---|---|
| Ordinary GNU DSO | `$ORIGIN` / `$ORIGIN` | Publishes | Identical complete file |
| Split storage, identical bytes | `$ORIGIN` / `$ORIGIN` | Refuses; sentinel preserved | Both read `$ORIGIN:x` |
| Distinct linked NEEDED | `$ORIGIN` / `$ORIGIN` | Same refusal | Same path on both; linked `zibpkgdep.so` and loaded `libpkgdep.so` both retained |
| Distinct linked path and NEEDED | `$XRIGIN` / `$ORIGIN` | Same refusal | Both read the named-source request `$ORIGIN:x` |

The selected ADD diagnostic on all three split sources is `linked string-pool ownership differs`. On the equal-spelling split input the successful SET changes eight bytes, one index byte plus seven old-pool cleanup bytes. The C++ ADD and SET instead grow the named pool and choose index 45. That is exactly the end of the unchanged 45-byte linked pool. Fresh runtime lookup succeeds, but fresh linked lookup at 45 fails. All published DSOs in this table still call the sibling provider and return **37** in a fresh glibc process with loader overrides removed. Withdrawing the sibling makes the original, selected SET and C++ ADD equal-spelling split controls all fail to load. Thus a successful native call does not establish the linked observation. Nor does uttering an ADD request establish that each pool should append to its *own* earlier string. [Complete names, diagnostics, commands and output hashes](results.json.gz)

The domain of successful source reads also matters. On a separate malformed source a later RPATH has an out-of-bounds index after a valid RUNPATH. Both print operations return the valid RUNPATH. C++ ADD succeeds; plain selected ADD refuses before publishing with `dynamic string table index out of bounds`. This is a failure of the complete ordinary operation. The terminal diagnostic alone does not identify its internal rejection stage.

Run `python3 -B replay.py SELECTED_NATIVE UPSTREAM_NATIVE` on GNU/Linux AArch64 with the two hash-pinned executables and GNU cc/objcopy. Its 11 source/operand cases compare both operations and both editors, with and without pre-edit printing (88 edit invocations). It additionally checks the malformed reader and withdrawal. The replay uses the prior case-60 DSO and the independently backed pair, creates no product build, and removes its temporary files. No shipping or proof implementation changed.
