# A mapped GNU version requirement on i386

The normal byte-valued request replaces `libchoice.so` with `other.so`. On both elected DYNAMIC tables the new NEEDED name is correct after the edit. glibc additionally selects a version-need record from its own DYNAMIC. Its `vn_file` names a dependency and must undergo the same substitution. The auxiliary version name, hash, flags and index have separate roles and are retained. See the prior [GNU auxiliary observation and loader controls](../../../after-runpath-frontier/version-needed-aux-review/README.md) and [substitution law](../../../after-runpath-frontier/needed-substitution/README.md).

[The generator](compare.py) extends the [distinct-indices fixture](../../../after-runpath-frontier/needed-implicit-site/fitting/replay.py). Use its `different-indices.source` and the two assembly provider objects `a/lib.o` and `b/lib.o` from the [mapped-provider fixture](../README.md). Supply the i386 cross-prefix with its linker and guest glibc, qemu-i386, the editor, and a new output directory. It links two providers exporting `choice@@VER_1`. The linked section's DYNAMIC lacks GNU version declarations in all three files. The versioned files add the declarations only to the table selected by the 4 KiB guest. The guest returns 35 using the original provider and 88 using the requested one.

| Runtime declarations | Source | CLI | Output | After setting only vn_file to 42 |
| --- | ---: | ---: | ---: | ---: |
| No GNU version table | 35 | 0 | 88 | — |
| Version chain, count 1 | 35 | 0 | 127 | 88 |
| Identical chain, count 0 | 35 | 0 | 127 | 88 |

Both [b83](b83.json) and [a4b](a4b.json) give these results. In the failing files the linked and guest NEEDED words select indices 31 and 42 respectively while the guest's `vn_file` still selects index 8. glibc fails in `_dl_check_map_versions`. The manual change affects one byte of this 32-bit scalar. The count-zero control shows that treating a zero `DT_VERNEEDNUM` as observed absence would leave the same live reference stale. This experiment exercises one outer record, one auxiliary and a real relocation. It does not imply how other loaders interpret disagreement between count and chain.

The separate output sentinel is executable before invoking the CLI. An initial reviewer trial left it non-executable, causing QEMU to return 1 even for the no-version control. The recorded runs correct that fixture error and distinguish loader diagnostics from failure to execute.

The [pinned upstream C++ executable](upstream.json) succeeds and the guest still uses the original provider, returning 35 in all three cases. Its NEEDED edit reaches the nominal table; the mapped NEEDED word stays at 8. On an ordinary stock i386 `libpthread.so.0`, a4b's `--replace-needed libc.so.6 so.6` updates both the NEEDED and the version-need filename, retaining the two auxiliaries.

[Shared-word replay](shared.py) overlays a declared GNU version-need section on the same physical record the guest consumes. Both sources run with 35 and expose a GNU need for `libchoice.so` through the section. In the first the requested name is stored at linked index 31 and runtime index 42. Writing 42 in the shared word selects the requested provider in the guest but yields an empty filename for the section consumer. In the second, the linked pool additionally stores the requested name at 42. The same three-word witness satisfies both consumers. a4b conservatively refuses both sources and preserves the destination. An empty intersection rules out a stored shared index on the first source, while other placements remain possible. [Recorded results](shared-a4b.json)
