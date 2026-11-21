# Bounded compaction caller comparison — unselected

This adds missing coverage, with **zero production retirement**. It is not a concision improvement: the two proof sources add 197 physical lines. Stop this comparison here.

`CompactPair.compact_three` reduces the actual production `CLI.compactDynamicRows`, rather than reproducing its loop. Its source family has exactly two non-NULL rows followed by NULL; the first callback removes its row and the second retains its row. `path_three` instantiates the callback used by the actual typed REMOVE-RPATH fallback. `needed_three` instantiates actual `removeNeededManyBytes`, including the original pool lookup and original name-set membership. No callback is evaluated on the terminator. `first_error`, `second_error`, `needed_invalid_first` and `stops_before_callback` retain the relevant original lookup/error ordering without assumptions about later callbacks.

`Readback.source_readback` combines this actual producer equation with the existing scalar codec/splice APIs. Given the retained original row's physical decoding and a 32-byte write bound, the actual result has the original file size and its actual typed decoder reads the adjusted retained row followed by NULL. Its premises concern only input bytes, supplied original typed `ElfFile`, source elections, and original callbacks. It does not assume a future result, validation, or writer WP. It does not acquire the typed source from a fresh parser; the actual Maps callers already receive a typed current state. This is a producer law, not a public flag/cache-drop/publication theorem or a general ELF validity theorem.

The retained row moves one slot left. Numeric tag `0x70000035` receives `value + 16` modulo UInt64, exactly as production does; ordinary rows keep their value. Slot-address plus relative value is consequently unchanged modulo word width. Five byte controls pass, including ordinary NEEDED, relative tag, overflow, and the discriminator against plain filtering (`0x1234` becomes `0x1244`). NULL is read by the same actual typed decoder, which includes its terminating row. These synthetic wire controls are not native-loader evidence.

The historical 171-line production-removal/Compact proof handles an arbitrary unchanged prefix with a single trailing path removed. This comparison covers a shifted suffix and a fallible original name callback but only this three-row family. Neither subsumes the other. No old proof or executable code was retired, and no follow-on generic loop framework is proposed.

All actual transitive product source and primary artifact identities and import sets were checked against the existing coherent selected ledger; all product sources in this cone also equal Git `cf186a435`. The borrowed tier's historical c326 label does not replace these per-module checks. `bindings.json` records each source/artifact/edge; `cost.json` is mechanically computed.

| Complete cone | Modules | Physical lines | Project edges |
|---|---:|---:|---:|
| Actual Maps | 88 | 27,925 | 220 |
| Maps + callback proof | 89 | 28,019 | 221 |
| Maps + source readback | 90 | 28,122 | 222 |
| Tests + source readback | 91 | 28,141 | 223 |
| Actual Flags | 142 | 33,254 | 334 |
| Flags union source readback | 144 | 33,451 | 336 |

No product source, native, or worktree was built. The isolated proof modules compile strictly and kernel-check with Lean 4.29.1; their standard axiom set is propext, Classical.choice and Quot.sound. `replay.py --lib COHERENT_SELECTED_TIER --sdk PINNED_SDK_BIN` verifies the complete 142-node product union and freshly builds/checks the three research modules in an automatically deleted directory. It does not recover a retired compiled tier; the immutable product sources are the selected Git inputs. The initial reserved-keyword parser failure is preserved separately; later proof-development failures were corrected before the clean replay.
