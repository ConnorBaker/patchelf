# Nix package checks on 893699da6

On the installed AArch64 Nix zlib 1.3.1, 893699da6 and 70333467d emitted identical bytes after setting the 8,201-byte RUNPATH and after GNU strip 2.42. Upstream also passed both stages. A fresh process loaded each library by filename, compressed 65,792 bytes through it and recovered the original bytes. All three outputs produced the same 585-byte compressed stream as the pristine library. [Original package and strip experiment](../strip-70333467d/nix.md)

Two GNU requesters again selected the Nix library, then two successive providers under their relocated directories. The genuine Nix reference scanner agreed with raw store-hash counts in all 18 observations. Both Lean revisions removed the retired Nix reference after both edits on both requesters. Upstream retained the reference when an exported name shared the search-path terminator. The deliberately absent reference had zero hits. The two Lean revisions' outputs were byte-identical at each stage.

## First DEBUG on the pristine library

The packaged library initially had no DEBUG tag. Its 576-byte DYNAMIC began at file offset 130024. Each editor accepted a bare first DEBUG and the compression client still passed. The two Lean releases produced identical bytes. With `--no-clobber-old-sections --add-debug-tag`, the previous release refused and kept the destination sentinel.

| Flagged producer | Active DYNAMIC file offset | Bytes at original DYNAMIC | Actual process mapping | zlib round trip |
| --- | ---: | --- | --- | --- |
| 893699da6 | 129080 | all 576 retained | r--p | 65,792 bytes |
| Upstream C++ | 199304 | all 576 retained | rw-p | 65,792 bytes |

Both published files stored a single zero-valued DEBUG entry. In fresh processes, glibc's link map identified the active DYNAMIC at the virtual address recorded by each file's PT_DYNAMIC. The permissions above came from that mapping in /proc/self/maps. The pristine library also had final permissions r--p. This measurement covers a dependency loaded with dlopen.

Run `python3 nix.py PREVIOUS CANDIDATE UPSTREAM NIX_REFERENCE_SCANNER receipt.json.gz` with the installed package and tools from the original experiment. The replay pins the earlier driver, compression client, three executables and scanner. Two fresh runs returned identical compressed receipts. [Replay](nix.py) · [Exact machine results](nix.json.gz)
