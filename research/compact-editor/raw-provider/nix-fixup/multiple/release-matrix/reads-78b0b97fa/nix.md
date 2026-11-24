# A linked compression client after a flagged rename

On a private copy of installed AArch64 Nix zlib 1.3.1, revision 78b0b97fa renamed `compress2` to the previously unused `private_package_compress2` with `--no-clobber-old-sections`. A C executable linked directly against the new name compressed 65,792 bytes and uncompressed them through the same library. The 585 compressed bytes matched the pristine package. Its function address belonged to the package's private libz.so.1. The renamed client failed eager binding with the pristine provider, and the original client failed eager binding with the renamed provider. Each diagnostic named the missing function. [Linked client](call.c)

| Producer | Bare rename | Flagged rename | Original 1,616-byte string pool after flagged rename |
| --- | --- | --- | --- |
| 893699da6 | client passed | refused, retained destination sentinel | no publication |
| 78b0b97fa | client passed | client passed | retained at file offset 5296 |
| Upstream C++ | client passed | client passed | retained at file offset 5296 |

Both Lean releases' bare output matched the selected flagged output byte for byte. Upstream's bare output changed the original string pool. This case measures a new successful public command on an ordinary packaged library.

## Retained package behavior

- The two Lean releases emitted identical bytes through the 8,201-byte search-path change and GNU strip 2.42. All three producers passed the zlib compression round trip after strip. Two relocated requesters called the original Nix provider and both successive replacements. The Nix scanner and raw counts agreed in all 18 states, including the absent control. [Strip and scanner experiment](../strip-70333467d/nix.md)
- Both Lean releases accepted flagged first DEBUG on pristine Nix zlib, retained the 576 original DYNAMIC bytes and produced identical files. The glibc link map identified the active table in a read-only mapping. Upstream also retained the old table and ran with a writable active mapping. [DEBUG experiment](../header-893699da6/nix.md)
- All three producers accepted flagged first cache BUILD for installed Nix zlib 1.3.2 and the Ubuntu libpng requester. A live program found the same descriptor as the named note. Repeated BUILD preserved file mtime. Withdrawing libpng's private provider switched its inflate binding from Nix zlib 1.3.2 to Ubuntu 1.3. Changing the search path cleared the stale descriptor and rebuilding recorded the new Nix provider. The decoded RGBA pixel stayed 112233ff. [Cache experiment](../cache-510192a2d/reader.md)

Run `python3 nix.py PREVIOUS CANDIDATE UPSTREAM NIX_REFERENCE_SCANNER receipt.json.gz` with the installed packages and build tools from those experiments. Two fresh runs produced byte-identical receipts. [Replay](nix.py) · [Machine results](nix.json.gz)
