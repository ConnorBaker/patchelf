# When a section names the interpreter and carries a note

The published MIPSel pair can install both requested paths, run the resulting guest and preserve every originally enrolled byte while changing the output of the existing NOTE reader. A second representation on the same original satisfies all of those observations together. The difference comes from which section the fresh directory elects for each role. [Original and fresh readers](DirectoryElection.lean) · [Source mutation, transferred representation and guest replay](section-role.py)

The original upstream program has 16 bytes between the beginning of its interpreter and the next section. In that space the replay puts an aligned ELF32 note with name length 1, descriptor length 0 and type 1. Its one name byte and its padding are zero. The section retains the name `.interp` and declares `SHT_NOTE`. GNU readelf decodes it as NT_VERSION. The first two bytes are 0x01 and NUL. The original PT_INTERP therefore opens a relative filename consisting of byte 0x01. We supplied that filename as a symlink to a genuine MIPSel loader. The original deliberately departs from the gABI special-section convention that assigns PROGBITS to the name `.interp`. Its NOTE record is structurally valid, the project admits it, and the guest actually runs. [Special-section types](https://gabi.xinuos.com/elf/03-sheader.html#special-sections) · [ELF note format](https://gabi.xinuos.com/elf/07-pheader.html#note-sections) · [Linux interpreter selection](https://github.com/torvalds/linux/blob/v6.12/fs/binfmt_elf.c) · [Project pathname interpretation](../../../../theory/ElfTheory/Interpreter.lean)

| Reading | Original | Paired SET | Transferred section |
| --- | --- | --- | --- |
| File bytes | 8,202 | 8,975 | 10,736 |
| Fresh interpreter pathname | byte 0x01 | `/lib/ld-linux-aarch64.so.1` | same requested pathname |
| Fresh opaque section NOTE lengths in order | 16, 32, 36 | 27, 32, 36 | 16, 32, 36 |
| All ordered NOTE payloads and mapped page-world answers equal the original | yes | no | yes |
| Fresh RUNPATH in named, linked and mapped pools | absent | `/foo:/bar:/xxxxxxxxxxxxxxx` | same requested RUNPATH |
| QEMU user-mode execution | Hello world, exit 0 | Hello world, exit 0 | Hello world, exit 0 |

QEMU used `-L` with the test root and a genuine MIPS loader at the requested path. The original received `LD_LIBRARY_PATH=/foo`. The two edited programs found libc through RUNPATH. The pair preserves all original `Built.held` areas and the mapped NOTE readings. Its fresh section header points the original `SHT_NOTE` role at a 27-byte pathname. The physical publication theorem still holds. [Pair permission and emitted bytes](ElfPairExtentProof.lean) · [Opaque section and per-world segment NOTE meanings](../../../../editor/Editor/ResolutionView.lean)

The transferred file keeps the original NOTE at section ordinal 1, with its original bytes and an empty name. An appended PROGBITS section owns the edited `.interp` name and its pathname. The new section directory preserves all other old ordinals. The replay redirects symbol-table section indices that formerly identified the named interpreter. The named and kernel pathname readers, the three RUNPATH readings, all `Built.held` areas and the complete `ResolutionNote.state` agree with their targets. This is one witness at this scope. The section count, table origin, ordinal of the named interpreter, its former name at ordinal 1 and the complete section table change. No symbol-resolution or arbitrary debugger observation has been inferred from the guest printing Hello world. [Witness construction](section-role.py) · [Checked observations](DirectoryElection.lean)

## The next package edit reads section names

The same pinned upstream invocation distinguishes two transferred files that differ in exactly one byte. It replaces `libc.so.6` with `libc-priv.so.6`. The first transfer gives the NOTE the empty name, which section zero already uses. The second elects the first nonempty NUL-terminated suffix in the original bounded section-name table that differs from every original section key. Here that is `symtab` at index 2, one byte into `.symtab`. Both transferred files still have 44 section records at the same origin. Their NOTE records, paths, segment geometry and pre-rename program results agree. An earlier successful experiment picked the resident suffix `build-id` by hand. The replay computes `symtab` from the original file. [Selection, one-byte control and actual invocation](section-role.py)

| Input to upstream REPLACE | Outcome | Ordered fresh section NOTE lengths after REPLACE | Complete original NOTE state retained |
| --- | --- | --- | --- |
| Original with the valid NOTE | Publishes | 16, 32, 36 | Yes |
| Ordinary paired SET | Publishes | 32, 36, 27 | No |
| Transfer with empty name | SIGABRT at `curOff == neededSpace` | No output examined | — |
| Transfer with elected name | Publishes | 16, 32, 36 | Yes |

The upstream writer sorts the section records by offset. Its rewrite reserves output once per replacement name, then emits once per matching record, including the null record. Giving the carrier the empty name makes the counts diverge. The control's one changed byte supplies a distinct key. The three successful outputs print the private dependency name and run with its file installed. Withdrawing only that file makes each exit 127 in both lazy and eager binding modes, even though the original libc is still present. The replay compares ordered bytes for both section and mapped NOTE observations on each actual successor. The general resource here is a pair of independently elected section records with compatible names at the next consumer. A spare row alone does not guarantee such an assignment. [Section sorting and key lookup](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L421-L465) · [Space per key](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1156-L1162) · [Writes per record](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L729-L745) · [Final size check](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1240-L1242) · [Actual fresh NOTE comparison](DirectoryElection.lean)

## Consequence for the design

The existing singleton keeps a stronger promise. Opening the file returned by a published singleton yields the entire predicted program and section arrays. Its LOAD offer changes a length in a fixed position, so the ordered list of original program-row bases and kinds must survive. Lean derives this directly from the actual decoded output and the source offer. On the singleton's actual MIPSel file, exchanging the PT_INTERP and REGINFO records leaves both path readings, section labels, complete section array and NOTE state unchanged while changing the program array. Flipping one byte of an opaque NOTE leaves both arrays and those path readings unchanged while changing NOTE state. These observations impose independent requirements. [New theorem and two controls](DirectoryElection.lean) · [Existing full-file guarantee](../../../../theory/ElfTheory/FirstPath.lean#L160) · [Source publication](../../../../theory/ElfTheory/FirstPathPublication.lean#L117)

For the general transformation, interpret the section directory on the candidate file, bind each consumer to the section it elects there and take the intersection of its requested and retained observations. A complete table or a read at an original address can be enrolled separately. Mathlib's preimage of a Cartesian product gives this intersection exactly. Lean's permutation and singleton laws can transport a unique filtered role. First-match pathnames, ordered NOTE carriers and last-mapped LOADs retain their actual election order. The project's dependent inverse also requires a derivation of the finite allowed assignments of roles to rows from the original resources and the requested meanings. If two consumers require different bytes from one previously shared row, the alternatives must include two records with consistent labels, indices, table bounds and mappings. The existing pair enumerates placements for shared roles. Comparing more output predicates on that set can refuse the example but cannot compute the feasible transferred file. No ordinary writer or proof was retired in this experiment. [Mathlib product preimage](https://github.com/leanprover-community/mathlib4/blob/25af27fb7047bced697eba2c9c7932584be12c21/Mathlib/Data/Set/Prod.lean#L180) · [Lean list permutation](https://github.com/leanprover/lean4/blob/84c7f508f95c62aaa5049cf220f7279d3fcfde1a/src/Init/Data/List/Perm.lean#L189) · [Dependent inverse and coverage premise](../../../../theory/ElfTheory/Dependent.lean) · [Prior fixed/moved/transferred program ordinals](moved-directory.md) · [Semantic operation comparison](../../../47-semantic-api-replacement-design.md) · [Limits of prior growing realization](../../../48-dependent-construction-and-growing-elf-design.md)

## Reproduction

Run on the narrow paired candidate built by the [ordinary-entry procedure](paired-entry.md). The replay uses the existing selected binary to generate its independent singleton controls and kernel-checks the singleton theorem. It compares the public paired file against the exact `ElfPairExtent.build?` result on the original before checking the transfer. The runtime tools are Ubuntu noble arm64 `qemu-user` 1:8.2.2+ds-0ubuntu1.18 and `libc6-mipsel-cross` 2.39-0ubuntu8cross2. Their downloaded .deb hashes are `0160e88bbcabb5fa400b6242ebc921302ad574e4d302c0123dabe4375438ae79` and `2dd58a305c355f00fe9c09482c4b922b2e00af3b83464f9336fade7c3e07751d`. Only the following three tools are needed from them.

| Input or output | SHA-256 |
| --- | --- |
| Rebuilt narrow paired command | 70d2a6857f4008ca180e13bb2ace34d2d2c8fa3272e4a8c38170ce927fd59008 |
| tests/no-rpath-prebuild/no-rpath-mipsel | 312a8b877d4e37b82f0fb412836053ef71d12ab7fe3fdc788846815b903707c1 |
| ElfPairExtent.lean | 4b802f9efe949a35f54b0fda716aaf6d7483885ff721c8788df8c08b8d19a9dd |
| ElfPairExtentProof.lean | 84f12fe12ea66ce6db2cc3987a8fadbd78d29130639e89121401bf8da60f75cd |
| qemu-mipsel | 49465d8d5688b2c00899ef077ab75cc93d3d927eee3e5ee6e5eddc68f5849420 |
| MIPSel ld.so.1 | 48fd5c16742995e6bcfce125be7a65397825397192526c9488dea9c95bc5f0c3 |
| MIPSel libc.so.6 | 12df122000c095939643d7207c28521501a77f28fcc75bba97a90059fb7c8206 |
| Original with the valid NOTE | 390a258e97c655f5cb2ef4f6159b6c65b34d2e843120fd67fd0fc3d91310e15f |
| Paired SET | 10c3cdc8b46804fa02b17503968e2ac7aace4448b5ad422a4d037a04d1d9e7f8 |
| Transfer with empty name | 5e4c5e50cffe1eb7f9256dccf9f42f8c1ba04dc437f1ce2639bcdcb796eae693 |
| Transfer with computed name | 4598056b151a19a6fae18bad22cbddaf44b200872e14edab0f1446cdd9c5a06b |
| Its output after REPLACE | c858619ca14e71adb87026b82b12f9d03be51a0a45ae4f341b942a5bdd3ba5af |
| Pinned assertion-enabled upstream editor | dbf608024211f36cac9ec246016cc39ad28be06c872728e4062ae8eee95101e7 |

The replay builds the upstream editor from its three pinned sources by default. Pass `--upstream` to reuse the same build. [Pinned sources and flags](../../../../theory/tests/needed_version.py)

```sh
python3 -B research/compact-editor/armhf-interpreter-prefix/joint-placement/section-role.py \
  --paired "$narrow" --qemu "$qemu_mipsel" --mipsel-libs "$guest_libs" --lean "$sdk/bin/lean"
```
