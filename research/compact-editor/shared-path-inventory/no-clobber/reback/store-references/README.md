# RUNPATH retirement after preserving the original DYNAMIC bytes

A real Nix store reference distinguished two DSOs whose loader behavior agreed. Both originally called `zlibVersion` from the same Nix zlib and returned 1.3.1. After rewriting RUNPATH to `$ORIGIN/relocated`, both called a private replacement and returned `relocated-61`. We checked the resolved provider file with `dladdr`, reopened RUNPATH, SONAME and NEEDED from each published file, and ran Nix 2.35.6's NAR scanner with the original zlib and a deliberately absent hash as its eligibility set. The absent hash never appeared. These are direct reference observations on one output file. [Linked caller](consumer.c) · [Assertions on all 30 files](replay.py) · [Nix reference set and NAR traversal](https://github.com/NixOS/nix/blob/4c9c2490ff10c6fc30f9675273af989569cf37da/src/libstore/path-references.cc#L20-L57)

Both inputs have their sole old hash at file offset 780. GNU ld placed the writable LOAD at 0xfe10 in the small library and at 0x1fe10 when we added 70,000 bytes of constant data. Both LOADs have file length 0x210, memory length 0x218 and alignment 0x10000. The research writer copies the backing between enclosing 64 KiB page boundaries. Those source ranges are [0, 131072) and [65536, 196608), with zeros beyond EOF. Only the former includes offset 780. The native kernel page size was 4096. [GNU source](package.c) · [Placement and padding](../Reback.lean) · [Original and final offsets](observed.txt)

| Operations, in publication order | Flagged upstream, small / padded | Research reback, small / padded |
|---|---|---|
| Set absent SONAME to existing spelling `probe`, then set RUNPATH in a separate process | 780 / 780 | 131852 / absent |
| Prepend new NEEDED `libm.so.6`, then set RUNPATH in a separate process | 780 / 780 | 780 and 131852 / 780 |
| Set RUNPATH and add NEEDED in one upstream command, or apply those two phases in upstream order on the research path | absent / absent | absent / absent |

The entries are file offsets of the old store hash after the last operation. Each nonempty cell also produced a positive Nix scanner result. The unflagged selected Lean SONAME followed by the same path edit dropped the hash on both files. On the flagged upstream command even a SONAME spelling already present in the pool grows the pool, and the flag suppresses overwriting replaced sections. The later path edit overwrites its selected unshared old spelling. On the padded research SONAME case the active string was the sole copy, so the old hash disappeared. In the NEEDED case the new spelling required growing the string pool; the old bytes at 780 survived that move on both research inputs. [First SONAME](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1630-L1708) · [Replaced section treatment](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L712-L727) · [Old path retirement](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1918-L1936) · [Full readings](observed.txt)

Changing the publication boundary can change the Nix result with identical final provider calls. In one upstream command SONAME runs before RUNPATH, which runs before NEEDED regardless of argument order. A combined SONAME/path request retained the hash on both inputs. A combined NEEDED/path request erased it before any new NEEDED storage could copy it. Running the research operations in upstream phase order recovered that result. Reusing the two-process NEEDED-first sequence as the meaning of the joint request gives the wrong answer. The research certificate covers names, operands and the original DYNAMIC extent. A statement about the final package reference set needs the hash scanner on final bytes and the correct publication boundary. [Upstream dispatcher](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2993-L3025) · [Checked meaning](../Reback.lean) · [Phase controls](replay.py)

## Replay

Use an AArch64 GNU environment with GCC, GNU ld.bfd, glibc, Lean 4.36.0-rc2 and the selected editor's built Lean interfaces. Pass a store zlib output with `lib/libz.so.1`. The program creates and removes its own temporary directory. It compiles a private replacement provider, the observation client and the adjacent Lean runner. The scanner executable is the small public Nix library client in the [editor instructions](../../../../../../editor/README.md#replaying-the-nix-store-reference-check).

```sh
python3 replay.py /path/to/upstream/patchelf /path/to/selected/patchelf /path/to/scan \
  /path/to/editor/.lake/build/lib/lean /nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1
```

The recorded run used GCC 13.3.0, GNU ld 2.42 and libnixstore 2.35.6. SHA-256 fingerprints bind the borrowed copies to the results.

| Input | SHA-256 |
|---|---|
| Upstream 2b4b49d36 | `617882561ce096761e1918148646a102ea447e0aac44447e6fc66ce3e2bcf64c` |
| Selected editor 5badb5b09 | `5adb124afdfe1e9b4afbe4175744665dd86005413ddd37c99c78d66be934f916` |
| Nix scanner | `8964177ffe818c93b33d895f6d22abe643993cf85baf8203c48656279152b6d0` |
| Reback.lean | `4ecdde0d45a4f4d6276729cba539c2bd64067ab06a26c80dfd64afacf5e94799` |
| Probe.lean | `4b7ded3e5be1b1533bea9c53ed79f7b5dbddec3aba5fc0d294d09cff43ba9616` |
| Editor/Dynamic.olean | `4c2e9f803bc41bd6a4728407100c9bb6cb5c35ff4fde3b8c19a4c1e32d6b3625` |
