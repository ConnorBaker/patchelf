# Which header bytes may restoration treat as padding?

Two inputs that both pass the selected default validator can give an invalid result from `FileTrailer.restore`. In this 193-byte original, the section-name string table is section 1. In the 128-byte proposal the table is absent and the index is zero. Both have their section headers at byte 64. With a declared ELF header size of 62, restoration treats bytes 62 and 63 as a hole. It copies the original index 1 over the new index 0. The proposal has only section 0, so its restored header fails the same validator. The gABI identifies this field as the section-name string-table index. [Executable construction and checks](HeaderSupport.lean) · [gABI ELF header](https://gabi.xinuos.com/elf/02-eheader.html#contents-of-the-elf-header).

| Declared header bytes | Original hole | Changed output offsets | Restored default validation | Original class reader |
|---:|---|---|---|---|
| 62 | [62, 64) | 62 | `badShstrndx 1 1` | refuses header size |
| 63 | [63, 64) | none | accepts | refuses header size |
| 64 | none | none | accepts | accepts |

The typed parser reads the fixed 64-byte ELF64 header. Its ordinary checks admit the two shorter declarations. Trailer ownership uses the declared `e_ehsize`. The changed stored-path writer also consumes a class-aware header interpretation that requires the 64-byte declaration. A proof about that real writer can use this stronger source fact. The generic claim that default validation alone protects the header across arbitrary restoration is false. These two-section controls exercise the actual restorer with independently supplied bytes. Evidence for a real selected FORCE writer is separate. [Current public result](../README.md) · [Sources and diagnostic replay](HeaderSupport.lean).

Run `LEAN_PATH="$PRODUCT_LIB" "$SDK_BIN/lean" -DwarningAsError=true --run HeaderSupport.lean` with the authenticated 599b3eb9f production modules and Lean 4.29.1. The check constructs all six images in memory and compares every emitted byte. The relevant definitions at that product revision are in `lean/Patchelf/Elf/ParseHeader.lean`, `ClassView.lean` and `FileTrailer.lean`.
