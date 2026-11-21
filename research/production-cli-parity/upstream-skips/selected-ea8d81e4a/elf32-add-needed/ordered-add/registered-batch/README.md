# Adding a normalized group of dependencies for two DYNAMIC addresses

Product `132155bae9b1a7989ca2d49904f66ba645e25bed` joins the batch constructor from `f3f34a416` to the registered-address caller from `8659fcc5e`. The ordinary handler passes all normalized names to one placement when its earlier realization declines the requested observation. It still tries the ordinary writer first. The two literal argument orders for libfoo.so and libbar.so produce the same bytes. A duplicate requested name adds one row. Original duplicate dependencies retain their order and multiplicity. Each new index names its own original counted operand in the packed string table. The fallback currently admits nonempty operands without embedded NUL. Eligible storage, agreement of source roles, ET_EXEC i386 mapping and the absence of a cache remain profile conditions.

On an elected source, the bounded reader starts at the original linked and mapped DYNAMIC address and uses that traversal’s STRTAB. Both it and the fresh header-selected traversals read the ordered dependency prefix. The compact representation writes a mirror at the old address. The sparse representation moves DYNAMIC backwards by eight bytes per new ELF32 row, so the original address skips that many numeric entries. In both cases the bounded traversal has the original number of active entries before its terminator.

The constructor recruits one available scalar occurrence per new name. It carries displaced named rows forward, leaves DEBUG at the same slot in the bounded suffix, and retains the ordered nine-tag string projection there. NULL, STRTAB, STRSZ, DEBUG and every elected string tag are ineligible for recruitment. Recruited entries remain present in the full header-selected table. `Rotation.capacity` gives the old row count for the suffix. `Witness.rowPermutation` relates the actual full rows to the baseline that prepends the new NEEDEDs and updates STRTAB and STRSZ. This is multiset equality over whole numeric tag/value pairs. The fixed-address client elects string reads. An application that reads a skipped scalar there has a different contract. Neither old-VA discovery on subsequent commands nor stability of arbitrary addresses follows.

`AcceptedAdd.fromPair` projects both layouts from original bytes and original/request resources, derives the actual relocation/object/import, cache and mapping checks, and reaches `flagFile`’s write following a successful original file read. It carries a witness for fresh role reads and the registered fixed dependency read. The separate `registeredWinner` theorem covers the earlier ordinary branch too, for any list whose actual call succeeds on an enrolled source. The source-to-success proof here covers a single invocation with one or two literal name operands and the documented profile. The reached IO result remains conditional on the external file effects. The theorem statements are in [UsefulAdd](UsefulAdd.lean) and [Registration](Registration.lean).

## Matched observations

| Fixture or trial | Result |
| --- | --- |
| Ordinary commands | 25 successful `Patchelf.Main` invocations on five original files. Fifteen independent original source certificates computed exactly the published bytes and reopened three registered nine-tag roles per file. |
| Held ordinary regression | All 20 cases from `5fe0a594a` passed on stripped and unstripped genuine LLD executables, fresh and existing outputs. Both independently interpreted the fixed address recovered from the original instruction and the fresh PT_DYNAMIC address. The singleton and repeated-single outputs match the earlier 8659 digests on both originals. |
| Compact and sparse layouts | Seven two-name constructions independently reopened. Each old 19- or 20-row bounded table still reads 19 or 20 rows. The full tables hold 21 or 22 rows. On these files the omitted old-address scalars are DT_REL and DT_RELSZ. Forcing DT_REL as the only reusable tag declines all four two-name requests because it occurs just once. |
| Discriminating source | On the unstripped compiled client, two names exceed the compact zero-fill-owner policy, so sparse succeeds at 5,724 bytes. Stripping alone allows compact at 3,132 bytes. The stripped sparse comparison also passes at 5,724 bytes. |
| Actual guest | 66 QEMU/loader runs on moved files and explicitly installed providers, with lazy/eager binding and provider withdrawals. Thirty successful runs printed matching dependency lists from the compiled direct-address loop and PT_DYNAMIC. The other 36 failed with status 127 and named the independently withdrawn dependency. |

Exact hashes, row values and first-file diagnostics are in [outputs](outputs.json), [rows](rows.json), [source results](source.log), [layout decisions](layouts.log) and [guest results](guest.json.gz). The first attempt to run this Main source with bare `lean --run Patchelf/Main.lean` could not resolve runFlags. The verified regression imports the compiled Patchelf.Main and invokes its actual main via the interpreter’s evaluation entry. The adapter preserves the tested ASCII arguments and propagates failure. It supplies no evidence for binary argv or a native patchelf build.

## Cost and replay

| Direct source graph | Modules | Physical | Nonblank | Imports |
| --- | ---: | ---: | ---: | ---: |
| 8659 Main | 145 | 34,007 | 30,484 | 341 |
| Joined Main | 145 | 34,047 | 30,522 | 341 |
| Joined UsefulAdd | 167 | 35,463 | 31,844 | 375 |
| Joined Main + UsefulAdd | 168 | 35,532 | 31,906 | 376 |

The joined ordinary source adds 40 physical lines. OrderedAdd grows 427 to 465, ClassNeeded grows 181 to 183, and Flags remains 1,336. The full 8659 singleton registration union had 168 modules and 35,448 physical lines, for a matched whole increase of 84 lines. The original product verification rebuilt the 20 source-reverse modules on the matched 8659 dependency graph and bound all 145. The 23 proof-only modules were freshly compiled. All 168 source digests, artifact digests and direct edges are recorded. These are imported sources, including proofs.

Run `python3 replay.py NORMAL SDK_BIN` with the exact 8659 or 132155ba direct compiler prefix and the pinned Lean 4.29.1 SDK. The script extracts Git sources, verifies reusable facets, compiles the missing modules, compares the complete compiler-selected dependency ledger and kernel checks the public roots. It then reproduces the ordinary and original-source comparisons from the pinned fixture archives. Append `--guest QEMU_I386 LD_LINUX LIBC` for the hash-checked guest run. It uses a temporary directory and does not build a native executable.
