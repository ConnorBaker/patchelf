# ELF32 ordinary/large-page add-needed supplement

This is a supplemental native experiment, not a replacement for the unchanged official 65/0/9 verdict. The original upstream `large-page-dynamic.sh` is included verbatim from `2b4b49d36b62690860414dd127f567be4f1f3208`; its native `./simple` invocation cannot execute transparently on this AArch64 host. We performed its `--add-needed libfoo.so` edit followed by explicit i386 qemu/ld-linux execution. Ordinary 4KiB and large 2MiB originals use the same compiler, C sources and base address per linker.

| Fixture family | Selected c92 | Joined ecbf | Upstream C++ |
| --- | --- | --- | --- |
| GNU ld, 4KiB and 2MiB | edit + lazy/eager execution pass | same bytes as selected | edit + lazy/eager execution pass |
| LLD, 4KiB and 2MiB, one terminator | refuses: missing spare dynamic row; input unchanged | same refusal | edit + lazy/eager execution pass |

All originals run `Hello World` with exit 0. Every successful edited output requires the newly added libfoo and its transitive libbar: withdrawing either returns 127. Old dependencies retain their order. The original input hash is checked after each edit. Root independently repeated joined/C++ on all four archived originals and confirmed these outcomes. This demonstrates a genuine no-spare-row allocation limitation at both page sizes; it does not establish a large-page-specific failure. The source-level realization followup is assigned to the common writer owner.

## Actual runtime table and writable DT_DEBUG

`replay.py` independently decodes ELF32 little-endian PHDRs and resolves each byte using the last contributing 4KiB file-page LOAD. It verifies that the whole elected DYNAMIC matches its declared file span and every byte is writable, alongside nominal writable-LOAD coverage. It records the actual DT_DEBUG ordinal, tag/value VAs, and each of its eight file origins and flags. This is a bounded 4KiB loader observation, not proof for every page size or arbitrary ELF mapping.

GNU ordinary DYNAMIC VA stays `0x8003f28`, large stays `0x87fff28`, length 200 in both Lean editors. Their DT_DEBUG row/value advances eight bytes within that same table, consuming spare NULL rows. C++ rehomes both GNU tables to `0x7fff2bc`, length 208. C++ rehomes both LLD tables to `0x7fff2f8`, length 168. All four bytes of every successful DT_DEBUG value select LOAD flags 6 (RW). Thus GNU success is actual package-effect evidence, not evidence that Lean's DYNAMIC rehome branch executed. There is no new formal source-useful theorem in this packet.

## Replay

Only Python 3, an existing editor, i386 qemu, ld-linux, and its libc are required. No compiler or research checkout is required to replay the archived inputs:

```sh
python3 replay.py --editor selected=/path/to/patchelf \
  --editor upstream=/path/to/reference-patchelf \
  --qemu /path/to/qemu-i386-static --loader /path/to/ld-linux.so.2 \
  --libdir /path/to/i386/lib --output /path/to/results.json
```

The script checks `fixtures.tar.gz` SHA256 `3c589be0b6330fcfe81d523d9bda0636eb16412acf93e61b30493820421bc21d` and all eight member hashes in `manifest.json`. It extracts into a self-cleaning directory, permits explicit LLD refusals, and requires GNU success. It checks meanings and execution, not a particular output hash/layout. `results.json.gz` records all three actual editor runs plus fresh DT_DEBUG readings; `replay-results.json.gz` records an independent final selected/C++ replay using the portable script.

Editor SHA256s: selected c92 `c08a20f024939600f0176b6515faeb9d8196accbcf79f8bd39c83c9d47082d5c`; joined ecbf `da9371eb6c5d0385f281b9db1b96b9513dd03b576bb307c425f01a24b89a5fdc`; pinned upstream `48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261`. No editor was rebuilt for this experiment.

## Reproduction and provenance

`build.sh MODE SDK_BIN LINKER HOST_LINKER_LIBS I386_PREFIX GENERIC_HEADERS OUTPUT` rebuilds originals with mode gnu/lld. We used existing LLVM 19.1.2 clang/LLD, target i386-linux-gnu, explicit recovered GNU libc startup objects, and GNU cross ld.bfd for the GNU family. `results.json.gz` records commands, source hashes and tool fingerprints; `runtime-provenance.json` records package URLs, package hashes and selected-member hashes. Missing SDK builtin headers were supplied by generic GCC13 stddef/stdarg headers after target system headers. No ARM-specific runtime was linked. GNU linker-only libraries were exposed only during compilation.

The C sources and original test script are unmodified upstream patchelf files under the repository GPLv3-or-later license. Archived executables also contain startup code from Ubuntu GNU libc 2.39 cross-development packages; see the package provenance and GNU libc LGPLv2.1-or-later licensing/source at <https://www.gnu.org/software/libc/> and <https://launchpad.net/ubuntu/+source/cross-toolchain-base>. No libc shared library or qemu binary is bundled. The small archive contains four generated application executables and four generated test libraries. Their libbar RPATH intentionally names an absent directory as upstream does; therefore an arbitrary output-directory rebuild need not have the same byte hash. The archive is the immutable replay input.

Both linker families use base `0x8000000`: an initial LLD default-base experiment collided with the explicit loader and failed before editing. `preparation-failure.txt` preserves that failed setup and the missing-header/linker-library attempts separately. None is counted as an editor failure.
