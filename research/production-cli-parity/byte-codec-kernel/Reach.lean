import Patchelf.Elf.ByteRoundtrip
open Patchelf.Elf
#print axioms readU16_writeU16
#print axioms readU32_writeU32
#print axioms readU64_writeU64
#print axioms parse_encode_roundtrip
#print axioms writeU64_readU64_extract
#print axioms DynEntry_write_decodeDynEntry_extract
#print axioms Symbol_write_decodeSymbol_extract
#print axioms ProgramHeader_write_decodePhdr_extract
#print axioms SectionHeader_write_decodeShdr_extract
