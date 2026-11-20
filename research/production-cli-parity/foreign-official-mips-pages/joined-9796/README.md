# Upstream cross-target scripts on 9796eb3d

Both original MIPS32 scripts passed on little- and big-endian inputs. After dependency removal, only libc.so.6 remained. The set-path script and a separate guest invocation both observed the expected exit code of 46. The i386 large-page script and its guest returned 0 and printed “Hello World”. The i386 output matched the earlier 4632802d result byte for byte. The successful MIPS set-path outputs differ between runs. The scripts requested different temporary paths, and replacing those path bytes after emission still leaves differences in the encoded segment extents; the guest behavior agreed. [Script results and file hashes](receipt.json)

Both supplementary non-PIE inputs admitted dependency and path removal. Set-path refused with “path growth requires only the null dynamic symbol”; the guest returned 127 when launched on the objcopy intermediate. These outcomes matched the earlier runs. The raw host and guest-enabled MIPS statuses are recorded separately. The cross-target guest uses QEMU with the target glibc sysroot.

The replay used the original scripts at upstream 2b4b49d3 and verified each against its Git blob. Use the MIPS runner from cf087eb2 and the i386 runner from 783373c5 as in the earlier replay, supplying the 9796eb3d binary. [Previous comparison and reproduction instructions](../joined-463/README.md)

A follow-up ran the unchanged successful set-path script twice in the same working directory for each endian, switching only the editor. The source and requested path were identical. Both writers then emitted byte-identical files on both endians. All four guests returned 46, and cross-readelf reported the same RPATH and MIPS_RLD_MAP_REL value 0x1fd84. [Matched-path comparison](matched-path.json)
