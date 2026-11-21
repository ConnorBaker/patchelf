import Patchelf.Elf.OpAdapterPreservation
open Patchelf.Elf
#print axioms decodePhdr_writeArray_at_index
#print axioms phdrs_decode_encode
#print axioms shdrs_decode_encode
#print axioms decodeDynEntry_writeArray_at_index
#print axioms decodeDynamic_encode_dynamic
#print axioms decodeSym_writeArray_at_index
#print axioms decodeDynsym_encode_dynsym
#print axioms parse_encode_roundtrip
#print axioms Adapter.tierD_roundtrip_of_eo_facts
#print axioms Adapter.toElfFile_removeRpath_tierD_roundtrip
#print axioms Adapter.toElfFile_removeNeeded_tierD_roundtrip
#eval (Decode.decodeDynamic (writeArray DynEntry.write #[⟨.null,0⟩, ⟨.needed,7⟩]) 0 2).size
#eval (Decode.decodeDynamic (writeArray DynEntry.write #[⟨.needed,7⟩, ⟨.null,0⟩]) 0 2).size
#eval (Decode.decodeDynamic ByteArray.empty 0 0).size
