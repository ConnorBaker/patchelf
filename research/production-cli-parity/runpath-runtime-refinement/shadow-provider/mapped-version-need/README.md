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
