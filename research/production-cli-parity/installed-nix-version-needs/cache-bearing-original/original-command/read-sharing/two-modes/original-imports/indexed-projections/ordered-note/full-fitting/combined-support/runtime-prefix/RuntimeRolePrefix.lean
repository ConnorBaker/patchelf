import RuntimePrefix
import RolePool
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
open VersionSupport.PoolRecords
namespace SourceRuntime

/-- Same role pool and selected root; only actually reached source records need
    an extension resource. Descriptor count/fuel monotonicity uses role_ok. -/
theorem role (original : Prefix body full) (root : Root r base)
    (source : readDemandChain v body r.layers ⟨r.pool⟩ base = .ok es)
    (records : ∀ e ∈ es, ∀ z ∈ e.reads,
      base ≤ z.pos ∧ z.pos%4=0 ∧ z.pos+16 ≤ 256^v.format.word ∧
        Window body full v r.layers z.pos 16) :
    PathVersionNeeds.role full v r = PathVersionNeeds.role body v r := by
  let a := image v body r base
  let b := image v full r base
  apply role_ok a b r r rfl rfl root root rfl original.size source
  intro e he
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨above,aligned,fit,window⟩ := records e he z hz
    have addr : base+(z.pos-base)=z.pos := by omega
    exact ⟨above,by simpa [translate,a,b,image,addr] using aligned,
      by simpa [translate,a,b,image,addr] using fit,
      by simpa [Image.read,translate,a,b,image,addr] using window.read original⟩
  · intro raw _ name lookup
    exact lookup
  · intro z _ raw _ name lookup
    exact lookup
end SourceRuntime
#print axioms SourceRuntime.role
