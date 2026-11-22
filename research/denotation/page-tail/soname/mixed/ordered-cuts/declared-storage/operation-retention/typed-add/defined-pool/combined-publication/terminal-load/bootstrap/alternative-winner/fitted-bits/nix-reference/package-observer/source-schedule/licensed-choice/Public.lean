import Caller
open Patchelf Elf ClassView StoredNeeded CLI SourceWindow
namespace Within

theorem useful (r : Backed src va base) (above : va ≥ 31) (rolesRead : pathNameSource src = .ok (some roles))
    (plan : MappedPathSet.prepare src roles 29 true text.isEmpty = .ok p)
    (resources : PathIndex.Resources p.format src text p.sites (fun _ => true) picked p.fixed p.reads)
    (key : ByteArray) (mask : UInt8) :
    let ws := PathIndex.words p.format picked ++ p.fixed
    let file := emit src ws
    let pos : Fin src.size := ⟨base+31,by have := r.bounds; omega⟩
    let j : Fin file.size := ⟨pos,by simpa only [file,emit_size] using pos.isLt⟩
    (∃ b, (b &&& mask = src[pos] &&& mask ∧ ¬key.data.toList <:+: (file.set j b).data.toList) ∧
      Licensed src (word pos b::ws) (reads src r.v base)) ↔
    ∃ out, Within.proposal src text key va mask = .ok (some out) ∧
      checkFileContext {consumers := observers va mask key} src out = .ok () := by
  intro ws file pos j
  rw [fromSource r above rolesRead plan resources]
  refine (fromWitness src key pos mask ws (reads src r.v base)).symm.trans ?_
  constructor
  · intro h
    obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp h
    exact ⟨out,congrArg Except.ok hit,observed r ws key mask hit⟩
  · rintro ⟨out,hit,_⟩
    exact Option.isSome_iff_exists.mpr ⟨out,Except.ok.inj hit⟩

end Within
#print axioms Within.useful
