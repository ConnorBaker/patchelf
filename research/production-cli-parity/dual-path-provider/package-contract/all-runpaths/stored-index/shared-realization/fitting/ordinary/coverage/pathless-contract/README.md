# Which DYNAMIC does the interpreter observe?

For this assertions-enabled AArch64 glibc, **a path entry in its own bootstrap table and successful passage through the path assertions are incompatible**. This includes repeated entries, a tag shadowed by another tag, and a tag whose value denotes an empty string. The result depends on which active table the request observes. A file reader and the interpreter can reach different tables in the same bytes. [Lean proof](BootstrapPath.lean) · [Six exact files and twelve native executions](results.json)

The installed glibc 2.44-57 source initializes the bootstrap slots to zero. On AArch64, `elf_machine_dynamic` uses the hidden `_DYNAMIC` symbol. The loader sets `bootstrap_map.l_ld` from this address and calls `elf_get_dynamic_info(&bootstrap_map, true, false)`. Its forward scan stops at the first DT_NULL. For ordinary tags below DT_NUM, each occurrence assigns a pointer to that row in the corresponding slot. Lines 133–134 assert that the RUNPATH and RPATH pointers, in that order, are null. `slotAfterScan` proves that these forward overwrites select exactly the production Lean `lastTag?` winner for arbitrary active rows. Native assertion diagnostics confirm this branch is enabled in the tested binary. The C-to-machine correspondence and incoming load context are explicit assumptions of the source interpretation. [Pinned glibc sources, member hashes and lines](glibc-source.json) · [Installed interpreter and Bash controls](../pathless-loader-independent/README.md)

`firstNull` applies the existing `StoredRunpath.active_prefix` to the scalar reader in `PrintPath.runtimeRows`. It puts no conditions on later slots. `noRequestedOccurrence` rules out an active row of the requested mode with the chosen first-NUL spelling, including empty. `readOfSharedTable` specializes the **complete production** `PrintPath.read` on its direct PT_DYNAMIC family. Given actual header selection, table/pool backing and a shared active sequence passing the path assertions, it returns `.ok (some {})`. That result reports an empty line. A reader of the printed bytes alone cannot distinguish true absence from an active empty spelling. The Lean module has 67 physical lines and imports only the existing print reader. [Proofs](BootstrapPath.lean) · [Transitive product sources, sizes and facets](bindings.json)

| Modification to the original Nix loader | Full Lean print result | Native loader and installed Bash |
| --- | --- | --- |
| Original, or two path tags after the first DT_NULL | Empty | Loader reports its version and Bash prints 42 |
| Active RPATH with index zero | Empty | Both stop at the RPATH assertion |
| Two active RPATHs, first empty and last `$ORIGIN/../lib` | `$ORIGIN/../lib` | Both stop at the RPATH assertion |
| Active RPATH with the requested text followed by empty RUNPATH | Empty | Both stop at the RUNPATH assertion |
| PT_DYNAMIC moved to offset 188904 with active RPATH, original bootstrap at offset 196120 retained pathless | `$ORIGIN/../lib` | Loader reports its version and Bash prints 42 |

The last case keeps the original bootstrap table and its references. The header directs the product reader to a new table and string pool within the first LOAD. The test establishes those two observed results together. Establishing which directories a running loader searches for a particular dependency additionally requires that caller’s lookup context. [Fixture construction and checked calls](cases.py) · [Actual Lean reader measurements](ObserveBootstrap.lean) · [Captured results](results.json)

The formal incompatibility applies when the bootstrap and request elect the same active table. The gABI associates the dynamic section named by `_DYNAMIC` with the `PT_DYNAMIC` segment. Deliberately splitting these owners is a control for a file reader accepting a representation outside that association. [gABI §8.3](https://gabi.xinuos.com/elf/08-dynamic.html#dynamic-section) · [Split-table guest and coherent neutral/path alternatives](../pathless-loader/README.md).

Both proof modules and their original bindings passed strict compilation and kernel checking on Lean 4.29.1. The proof closure is 12 modules and 3,742 physical Lean lines. Adding the 19-line observation runner gives 13 modules, 3,761 lines and 12 direct project imports. Production code retired is zero. A cold replay builds only these eleven pinned product modules and the two research modules from Git. It uses the exact AArch64 loader and Bash identities, records their exit codes, and cleans its temporary tree. [Pinned source graph](bindings.json) · [Replay](replay.py)

```sh
python3 -B replay.py /path/to/lean-4.29.1/bin
```
