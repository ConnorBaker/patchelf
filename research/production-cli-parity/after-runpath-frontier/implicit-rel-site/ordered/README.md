# The second REL reads the first REL's output

For the counted i386 R_386_RELATIVE phase, interpret each selected row at site s as a transition on memory M. Read the current little-endian 32-bit word M[s..s+4), add the fixed load bias modulo 2^32, and write four bytes back to the same span. Fold the transitions in the order glibc executes them. The consulted value at each step is the word before *that* write. [glibc ordered relative loop](https://github.com/bminor/glibc/blob/glibc-2.39/elf/do-rel.h#L104-L115) · [i386 machine operation](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/i386/dl-machine.h#L408-L415)

For this deterministic phase, equal initial memory on the union of selected sites, the same ordered site addresses with the same operation types, and equal bias suffice for equal consulted words and equal final bytes on that union. The argument is induction over the ordered rows. Both reads select the same four equal bytes; equal arithmetic produces equal write bytes, and the remaining bytes of the union keep their previous equality. An additional final projection outside the union needs equality on those initially unmodified bytes as well. This argument assumes the same address domain and access success and no other concurrent or interleaved writes. It does not assert that initial file bytes capture memory at every phase. [Executable byte transition and guest assertions](replay.py)

| Fixture | What the guest and the sequential model observed at bias 0x400000 |
|---|---|
| Two aligned rows at the same normal site | Initial 0x12345678, then 0x12745678 after the first write, finally 0x12b45678 |
| Two aligned rows at a file/BSS boundary | Initial 0x00007f34, then 0x00407f34, finally 0x00807f34. Four physical bytes at the initial file origin would instead give 0xcafe7f34 |
| File/BSS first site and another site two bytes later | Original second word is zero. The second operation reads 0x40 contributed by the preceding write |
| Two partly overlapping rows, at displacements 0 and 1 | Order [0,1] leaves 78563f40d4c3b2a1. Order [1,0] leaves 78563f40d5c3b2a1. All eight initial bytes and both selected sites were identical across orders |

The PIE writes its measured bias and final eight bytes to stdout. Separate zero-, one- and two-active-row controls expose the initial and intermediate states; the unused suffix uses R_386_NONE. For each of six geometries we executed all three prefixes, both before and after a normal disjoint RUNPATH change. All 36 guest outputs matched the sequential model. The split site's first two bytes are mapped file data, while its last two bytes are zero-filled memory; a deliberately nonzero, unallocated trailer follows the data in the physical file. The partially overlapping controls include unaligned accesses accepted by this i386 guest. The repeated full-word and split full-word examples are aligned. [Assembly](phases.s) · [Complete traces with bias and source/target hashes](traces.json)

Use the same pinned cross tools, qemu-i386, guest loader, and 7542460 binary as the [callback test](../README.md). The phase reader here covers these specific nominal LOADs and RELATIVE operations. Broader page overlays, earlier loader phases, foreign alignment contracts, and symbol-dependent relocations need their own interpretation.

```sh
python3 replay.py --as "$I386_AS" --ld "$I386_LD" --host-libs "$HOST_TOOL_LIBS" --guest "$I386_PREFIX" --qemu "$QEMU_I386" --lean "$LEAN_PATCHELF" --out "$OUT"
```
