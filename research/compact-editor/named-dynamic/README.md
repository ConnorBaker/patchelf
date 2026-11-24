# A search path elected by the section table

GNU ld produces a named, file-backed `.dynamic` and linked `.dynstr`; one LOAD covers both. The program-header list is PHDR, LOAD, INTERP. GNU objdump -p reports the named Dynamic Section, while GNU readelf -d reports no dynamic section on both original and edited objects. The official script checks readelf -l for a single PHDR match. Upstream SET selects both sections by name. [Fixture](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/phdr-corruption.ld) · [Official check](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/tests/phdr-corruption.sh) · [C++ selection](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1809-L1842)

On suite input `f59792af664c4ec37659a9d9b3cba0de40fcfd312ce3feed9ff6a97a1c0faea1`, previous compact SET refuses with “requires one PT_DYNAMIC”. For `/packages/lib`, pinned C++ emits `cf23fee9e99306332ed6837afba4e019e54019e4536f547172689a10e9902ad5`, and guarded Lean emits `0108e27a412a7ff9261cbd3a9d75a31079ed33d5d8704366c89c2c61b83f86a7`. Both reopen via either patchelf and GNU objdump. Both retain one coherent PHDR and the absence of PT_DYNAMIC. C++ keeps e_phoff=64 and adds a fourth, RW LOAD. Lean moves the four-row PHDR table to 65536 and adds a readable LOAD. For both programs, adding the original print emits one empty line and produces identical file bytes. A subsequent different Lean SET reopens as `/packages/other` in C++. This fixture measures package metadata; it supplies no evidence of runtime path resolution. [Reproducer](replay.py)

## Source domain

The same DYNAMIC row reader serves both cases. A present PT_DYNAMIC must be unique and agree with the section's physical origin and virtual address. When it is absent, the named section and pool must agree with the section kind and link. Existing file mapping, declared object and structural checks remain. The startup adjustment model has no standard loader writes through an absent program table. Code in the package can still read the DYNAMIC bytes. A missing path is installed after all original active rows by the existing two-cell terminal writer. It retains the original NULL operand even if the following, dormant cell was a RUNPATH. [Candidate](guarded.patch)

| Consumer on the new class | Scope |
|---|---|
| Print path, dependencies and SONAME | The ordinary readers can return linked, mapped named data. |
| SET, ADD, SHRINK, force-RPATH | Existing path names and roles may change. An absent path uses the old stop. |
| Other name assignments | The common assignment can return an identity. Changing a non-path role or name requires a program DYNAMIC. New NEEDED/SONAME insertion also requires one. |
| Delete | An absent deletion may return original bytes under its existing theorem. Actual compaction requires a program owner. |
| DEBUG, NODEFLIB and resolution-cache BUILD | The numeric prefix and cache selectors retain their runtime-owner requirement. The intermediate generalization had admitted these too. |
| Relocations, split debug and unallocated sections | The full relocation-support pass still requires a program DYNAMIC. GNU only-keep-debug stays a silent identity. An unallocated `.dynamic` physically outside its LOAD still refuses even where C++ can edit it. |

The acquire order now checks for a section before comparing the optional program. For a static ELF missing both, the diagnostic changes from “requires one PT_DYNAMIC” to “requires one SHT_DYNAMIC”. Upstream reports the missing named section. Diagnostic precedence on other multiple faults remains unverified. [Measured controls](results.txt)

## Direct reader and whole change

An independently linked AArch64 ET_DYN reads the first byte of `_DYNAMIC` without any PT_DYNAMIC. Its original exit is 245. The head-first experiment changed it to 29 while installing a readable RUNPATH. Declaring that byte as a one-byte STT_OBJECT made the same implementation choose terminal and preserve 245. The guarded candidate preserves 245 with or without the declaration. Upstream returned 90 for these direct readers. Arbitrary unregistered code could also read the old stop or spare cell; those cells do change. [Guest and control](replay.py)

Against `4af40f904ded9f03e7926164f15e5b4669915807`, the guarded patch adds 31 and removes 11 physical Lean lines with zero C or allocator changes. The head-first experiment cost seven net lines. Adding named ownership and ordinal retention cost thirteen net but widened numeric and cache admission. The final twenty-line increase retains the narrower scope above. Existing `Editor.DynamicPrefixProof` rebuilt. Its default numeric prefix reader still requires a program DYNAMIC. The setter retains its successful-output proof; an original-file implication for successful public construction on the new class remains open. [Existing numeric proof](../../../editor/Editor/DynamicPrefixProof.lean)

The guarded native is `522cb973d2a20e6b54933fc612053f30dcab5d4f1bf5479bc954d90a26016b4c`. Apply `guarded.patch` at the recorded base using `patch -p1`. From `editor`, run `lake build patchelf Editor.DynamicPrefixProof` with Lean 4.36.0-rc2. On GNU AArch64 run the following. Omitting `--fixture` regenerates the upstream inputs with local DWARF paths.

```sh
python3 replay.py --cpp /path/to/pinned/cpp --selected /path/to/previous/patchelf --candidate /path/to/new/patchelf --fixture /path/to/suite-object
```
