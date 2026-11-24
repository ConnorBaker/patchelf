# A header observer distinguishes append from reuse

On a GNU BFD shared library, first BUILD followed by SET leaves the cache name in a section-name table with address zero. Without an object following the ELF header, both the existing append construction and the always-reuse construction published the named cache and the provider returned 37. Append elected the new section directory at file offset 262936 and moved the active string table. Reuse elected offset 262736 and retained the active string table at the previous file offset. An on-disk section-directory reader can distinguish these successful publications.

Three copies placed the complete original section directory in an aligned trailer while retaining its rows. The library's declared one-byte object was assigned to the low byte of e_shoff using the maintained header-reader fixture. A compiled function read that object in a fresh process. The low bytes of the two possible new section directory offsets were 24 and 80.

| Original observed byte | Append BUILD | Always-reuse BUILD |
| ---: | --- | --- |
| 24 | published, provider 37, object 24 | refused, retained destination |
| 80 | refused, retained destination | published, provider 37, object 80 |
| 120 | refused, retained destination | refused, retained destination |

Both refusals come from the cache-metadata write intersecting a retained reader. The source with observed value 24 is a counterexample to unconditional replacement of append by reuse at matched admission. The existing zero-address policy preserves prior output across originally admitted inputs. The address value itself imposes no requirement to append.

The kernel-checked choice law shows that trying two **complete checked publications** admits the union of their success domains and carries any postcondition established by both. This includes header and section observers checked inside each branch. It applies to the pure constructor before the writer. A later command-phase check must also be inside the branch being retried, or covered by a separate preservation law, to claim that larger success domain. Reuse-first fallback chooses different bytes when both branches succeed on the unobserved input. [Checked law](Choice.lean) · [Machine results](receipt.json.gz)

Run `python3 replay.py REPO_ROOT ORIGINAL_1621 ALWAYS_REUSE receipt.json.gz`. Build the always-reuse executable by applying ../reuse.patch and replacing `if names.va == 0 then none else StringPool.stored existing sectionName` with `StringPool.stored existing sectionName` in a private checkout. Lean 4.36.0-rc2 checked Choice.lean. [Package replay](replay.py)
