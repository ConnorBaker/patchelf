import Read
open Patchelf Elf ClassView StoredNeeded CLI
namespace SourceWindow

theorem windowContext (out key : ByteArray) (mask : UInt8) (r : Backed src va base)
    (keep : reading va mask out = reading va mask src) (clean : FileByte.contains out.data key.data = false) :
    checkFileContext {consumers := observers va mask key} src out = .ok () := by
  have read := parts src va mask base r.v r.layers r.pht r.parsed r.activation r.origin r.bounds
  by_cases equal : (src == out) = true <;>
    simp [checkFileContext,observers,FileConsumer.retain,keep,read,clean,equal,need,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem original_observers {src text key : ByteArray} {va base : Nat} {mask byte : UInt8}
    (r : Backed src va base) (above : va ≥ 31)
    (rolesRead : pathNameSource src = .ok (some roles))
    (plan : MappedPathSet.prepare src roles 29 true text.isEmpty = .ok p)
    (resources : PathIndex.Resources p.format src text p.sites (fun _ => true) picked p.fixed p.reads)
    : let ws := PathIndex.words p.format picked ++ p.fixed
      let file := emit src ws
      let i : Fin file.size := ⟨base+31,by simp [file]; have := r.bounds; omega⟩
      preferred file key i (src[base+31]'(by have := r.bounds; omega)) mask = some byte →
      rights r ((⟨base+31,1⟩,⟨#[byte]⟩)::ws) →
      proposal src text key va mask = .ok (some (file.set i byte)) ∧
        checkFileContext {consumers := observers va mask key} src (file.set i byte) = .ok () := by
  intro ws file i selected licensed
  obtain ⟨bit,clean⟩ := preferredSound _ _ _ _ _ _ selected
  constructor
  · have bound := r.bounds
    simp only [proposal,mapped,r.parsed,r.activation,r.origin,above,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,dif_pos (show base+31 < src.size by omega)]
    rw [fromResources rolesRead plan resources]
    simp
    exact ⟨byte,selected,rfl⟩
  · exact windowContext _ _ _ r (reading_set r licensed bit) clean

end SourceWindow
#print axioms SourceWindow.original_observers
