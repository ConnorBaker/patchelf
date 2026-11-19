import VersionNeedReader
namespace ElfDenotation.LocalRoles.VersionNeed.Reconstruction
open Growth Growth.FormatSpec ScalarDescriptionProbe RoleCore

def needValues (row : Reader.NeedRaw) : Schema.Values Reader.needSchema :=
  ⟨row.revision,row.count,row.file,row.aux,row.next,⟨⟩⟩
def auxValues (row : Reader.AuxRaw) : Schema.Values Reader.auxSchema :=
  ⟨row.hash,row.flags,row.other,row.name,row.next,⟨⟩⟩
def emitNeed (source : Buffer) (order : ByteOrder) (row : Reader.NeedRaw) : Buffer :=
  Schema.emitRow order Reader.needSchema source (needValues row)
def emitAux (source : Buffer) (order : ByteOrder) (row : Reader.AuxRaw) : Buffer :=
  Schema.emitRow order Reader.auxSchema source (auxValues row)

/-- Raw auxiliary name indices are reused; relative links are reconstructed, not copied. -/
structure AuxPlan where
  raw : Reader.AuxRaw
  text : Text

def AuxPlan.meaning (entry : AuxPlan) : Aux :=
  ⟨entry.text,UInt32.ofNat entry.raw.hash.val,UInt16.ofNat entry.raw.flags.val,UInt16.ofNat entry.raw.other.val⟩
def AuxPlan.row (entry : AuxPlan) (last : Bool) : Reader.AuxRaw :=
  {entry.raw with next := if last then ⟨0,by decide⟩ else ⟨16,by decide⟩}

structure NeedPlan where
  revision : Fin (256^2)
  revisionOne : revision.val = 1
  file : Fin (256^4)
  filename : Text
  aux : List AuxPlan
  nonempty : aux ≠ []
  countFits : aux.length < 256^2
  linkFits : 16*(1+aux.length) < 256^4

def NeedPlan.meaning (entry : NeedPlan) : Need :=
  ⟨entry.filename,UInt16.ofNat entry.revision.val,entry.aux.map AuxPlan.meaning⟩
def NeedPlan.row (entry : NeedPlan) (last : Bool) : Reader.NeedRaw :=
  ⟨entry.revision,⟨entry.aux.length,entry.countFits⟩,entry.file,⟨16,by decide⟩,
    if last then ⟨0,by decide⟩ else ⟨16*(1+entry.aux.length),entry.linkFits⟩⟩
def auxRows : List AuxPlan → List Reader.AuxRaw
  | [] => []
  | entry::rest => entry.row rest.isEmpty :: auxRows rest

def emitBlock (source : Buffer) (order : ByteOrder) (entry : NeedPlan) (last : Bool) : Buffer :=
  Schema.emitRows order Reader.auxSchema (emitNeed source order (entry.row last))
    ((auxRows entry.aux).map auxValues)

@[simp] theorem auxRows_length (entries : List AuxPlan) : (auxRows entries).length = entries.length := by
  induction entries with
  | nil => rfl
  | cons entry rest ih => simp [auxRows,ih]
@[simp] theorem emitBlock_size (source : Buffer) (order : ByteOrder) (entry : NeedPlan) (last : Bool) :
    (emitBlock source order entry last).size = source.size+16*(1+entry.aux.length) := by
  simp only [emitBlock,Schema.emitRows_size,List.length_map,auxRows_length,emitNeed,Schema.emitRow_size]
  change source.size+16+entry.aux.length*16 = _
  omega

end ElfDenotation.LocalRoles.VersionNeed.Reconstruction
