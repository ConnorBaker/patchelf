import PreparedByte
import Patchelf.CLI
open Patchelf.Elf Encoder Reader Patchelf.CLI
namespace FixedOrigin.Payload
abbrev Values := Array (UInt32 × UInt32 × ByteArray)
def plannedWindow (t : ElfFile) (lo hi : Nat) : ByteArray :=
  ⟨Array.ofFn (n:=min hi (encodedFileSize t)-lo) fun i => plannedByte t (lo+i)⟩

theorem plannedWindow_eq (t : ElfFile) (lo hi : Nat) :
    (encodeBody t).extract lo hi = plannedWindow t lo hi := by
  apply ByteArray.ext_getElem
  · rw [ByteArray.size_extract,encodeBody_size_eq]
    exact (Array.size_ofFn ..).symm
  · intro i ib _
    have fit : lo+i < encodedFileSize t := by
      simp only [ByteArray.size_extract,encodeBody_size_eq] at ib; omega
    have r := plannedByte_eq t (lo+i) fit
    unfold readU8 at r
    rw [dif_pos (by simpa only [encodeBody_size_eq] using fit)] at r
    rw [ByteArray.getElem_extract]
    rw [r]
    simp only [plannedWindow,ByteArray.getElem_eq_getElem_data,Array.getElem_ofFn]

def chosen (p : ProgramHeader) :=
  pathNoteProgram p || p.type == Layout.PhType.PT_INTERP || p.type == Layout.PhType.PT_GNU_EH_FRAME

def collect (size : Nat) (window : Nat → Nat → ByteArray) (e : ElfFile) : Except String Values := do
  let mut values := #[]
  for p in e.phdrs do
    if chosen p then
      let stop := p.offset.val + p.filesz.val
      if stop > size then throw "unbacked program payload"
      values := values.push (p.type.raw,p.flags,window p.offset.val stop)
  return values

theorem actual (src : ByteArray) (e : ElfFile) :
    pathProgramPayloads src e = collect src.size src.extract e := rfl

theorem planned (e : ElfFile) : pathProgramPayloads (encodeBody e) e =
    collect (encodedFileSize e) (plannedWindow e) e := by
  rw [actual,encodeBody_size_eq]
  exact congrArg (fun w => collect (encodedFileSize e) w e) (funext fun lo => funext fun hi => plannedWindow_eq e lo hi)

private def observed (x : Except String α) : Except String {v // x=.ok v} :=
  match x with
  | .error e => .error e
  | .ok v => .ok ⟨v,rfl⟩

def matching (src : ByteArray) (old t : ElfFile) : Except String
    {values // pathProgramPayloads src old=.ok values ∧ pathProgramPayloads (encodeBody t) t=.ok values} := do
  let ⟨values,h⟩ ← observed (pathProgramPayloads src old)
  let ⟨after,g⟩ ← observed (collect (encodedFileSize t) (plannedWindow t) t)
  if hq : after=values then return ⟨values,h,by rw [planned,g,hq]⟩
  throw "planned program flags, order or bytes differ"
end FixedOrigin.Payload
#print axioms FixedOrigin.Payload.matching
