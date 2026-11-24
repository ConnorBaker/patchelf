# Nix zlib through GNU strip and package relocation

A fresh process loaded the installed Nix zlib 1.3.1, compressed 65,792 bytes and recovered the entire input with its own uncompress function. Each editor set the same 8,201-byte origin-relative plugin search path on a copy of the same library. All three edited copies passed the same round trip. GNU strip 2.42 then wrote each deployment copy into a new directory. All three strip commands exited zero and all three path printers still returned the requested search path.

| Producer | Edited program header offset | Stripped file bytes | GNU strip stderr | zlib round trip after strip |
| --- | ---: | ---: | --- | --- |
| fd0e939c8 | 262144 | 208728 | adjusted .dynstr load address | failed before reporting a version |
| 70333467d | 262152 | 143200 | empty | 1.3.1, 585 compressed bytes |
| Upstream C++ | 64 | 211032 | empty | 1.3.1, 585 compressed bytes |

On 70333467d, strip moved the last LOAD's file offset from 262152 to 131080 and retained its virtual address. The compressed stream matched the pristine library byte for byte. The original package SHA-256 was `35fdab7e22bb69b92d62f390a28b2c13c64b6500527a0eeba701a7e0c101e246`.

Two GNU requesters were built from the same source as the previous extent comparison. One had a private search path. The other shared its final suffix and terminator with an exported symbol. After each of two successive SETs, the replay moved the emitted requester, invoked its zlib call from a fresh process, and identified the provider by file identity. All three editors selected Nix zlib 1.3.1 initially, then provider-0 and provider-1. Both Lean revisions removed the original store hash on both edits of both requesters. Upstream retained it on both edits with the shared suffix. The genuine Nix reference scanner agreed with raw hash counts in all 18 states and never reported the absent control. [Previous extent comparison](../extent-fd0e939c8/nix.md)

Run `python3 nix.py PREVIOUS CANDIDATE UPSTREAM NIX_REFERENCE_SCANNER receipt.json.gz` from this directory with the recorded Nix store package installed, GNU binutils and a C compiler. The driver verifies the three editor hashes and scanner hash before editing. Two fresh runs produced identical compressed receipts. [Machine results](nix.json.gz) · [Driver](nix.py) · [Compression client](zlib_client.py)
