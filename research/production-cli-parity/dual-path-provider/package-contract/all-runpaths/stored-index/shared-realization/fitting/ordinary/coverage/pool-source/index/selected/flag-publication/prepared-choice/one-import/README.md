# A one-byte program payload distinguishes two public RPATH placements

The case 75 test commit `ad010534d8984b7a0ae42feadc1ec34f84ccaecd` is a test-only child of `6873e3f040aa5ef8ba8137538be337e4e7ffcfdc`. A new shell case, 58 Python lines and a 989-byte gzip exercise the ordinary file command. The test reuses case 74's RPATH, getpid relocation and live binding checks, then independently finds the emitted OS-specific program header by type and follows its file extent. Both source variants must publish to a distinct fresh destination. The assertions compare meaning and leave placement open.

The fixture is the same GNU ld 2.42 compiled function as [case 74](../../../moved-versions/after-clean/one-import/README.md), with a link-time maximum page size of 8192. On AArch64 Ubuntu with GCC 13.3.0 the complete commands are

```sh
cat >source.c <<'C'
extern int getpid(void);
int probe(void) { return getpid() > 0 ? 42 : 0; }
C
cc -O2 -fPIC -c source.c
ld -shared --hash-style=both --build-id=none -z now -z max-page-size=8192 \
  --disable-new-dtags -soname libsmall.so -rpath '$ORIGIN/' -o linked.so source.o -lc
sha256sum linked.so
# 223fd61afb9d00402b5a0b6d7b8a0bbac131bd71967f85fb0c115c3ec27d46a5
```

The fixture builder claims existing zero bytes through file offset 0xff0 as part of the readable executable LOAD. It replaces GNU_STACK with a read-only one-byte program of OS-specific type 0x60000001, selecting byte 40 or 43 of the ELF header. These are the low and a higher byte of the original section-table offset. Accommodating the enlarged dynamic string pool in the earlier layout changes the low byte. The later pool placement preserves it. With the higher byte both before and after have zero there. In that case both editors emit the identical larger file. The mover requires output size equal to input size, so that success distinguishes the earlier layout. The mandatory test does not compare section-table offsets, winner, file size, version-pointer coordinates or output digest.

The original 4 KiB case 74 library does not demonstrate this pair on the same growing request. An experimental file-only insertion created room for both placements, but the fallback result had overlapping page-rounded LOADs and glibc refused to load it. Relinking the tiny original at 8 KiB puts the writable LOAD on a separate 4 KiB page in both resulting layouts. The product test requires live loading on supported native hosts. No installed Conda package, compiler or external readelf is needed to run it.

```sh
PATCHELF_BIN=/absolute/editor sh lean/tests/cases/75-cli-rpath-os-payload.sh
```

Case 75 passed against 6873's source-bound ordinary VM and its single normal Lake executable (SHA-256 `f359b786abbd4dc6e65a0736dc4db3130d62f6952660248f4549579b22499543`). The 5590 native refused the low-byte edit with the OS-specific payload diagnostic and left the destination absent. The 6873 native emitted 10,088 bytes with the requested RPATH and byte value 40. For the higher-byte control, both natives emitted the same 17,880 bytes with value zero. On AArch64 Linux/glibc with 4 KiB pages, all original and successful outputs loaded, returned 42 and reported getpid version word 2 in memory. The VM and native output digests agreed on both variants. [Exact sources, verdicts, bytes and digests](results.json) · [Portable test patch](case75.patch.gz)
