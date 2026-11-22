import Patchelf.CLI.Flags
open Patchelf Elf ClassView MappedPathSet CLI
namespace PackageSet
abbrev E := Except String

def role (b : ByteArray) : E PathNameSource := do
  let some r ← pathNameSource b | throw "missing enrolled dynamic roles"
  return r

def observe (raw : ByteArray) : FileConsumer := ⟨"package SET observations",fun src out => do
  let s ← role src
  let t ← role out
  let wanted ← PathOccurrences.goal src s raw false
  need (wanted == normalize t.meaning) "changed enrolled path or dynamic names"
  PathVersionNeeds.check src s out t
  let old ← initialObjectsAt src s
  let fresh ← initialObjectsAt out t
  need (old == fresh) "changed enrolled package objects"
  let os ← osPathPayloads src
  need (os == (← osPathPayloads out)) "changed enrolled OS payloads"
  retainRuntimeRelocations src out⟩

end PackageSet
namespace PackageSet
def Denotes (src out raw : ByteArray) : Prop :=
  ∃ s t wanted old fresh a b,
    role src = .ok s ∧ role out = .ok t ∧ PathOccurrences.goal src s raw false = .ok wanted ∧
    (wanted == normalize t.meaning) = true ∧ PathVersionNeeds.check src s out t = .ok () ∧
    initialObjectsAt src s = .ok old ∧ initialObjectsAt out t = .ok fresh ∧
    (old == fresh) = true ∧ osPathPayloads src = .ok a ∧ osPathPayloads out = .ok b ∧
    (a == b) = true ∧ retainRuntimeRelocations src out = .ok ()

private theorem bindOk {a : E α} {f : α → E β} :
    (a >>= f) = .ok y ↔ ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a <;> simp [Bind.bind,Except.bind]

private theorem requireOk {c : Bool} : need c why = .ok () ↔ c = true := by
  cases c <;> simp [need, pure, Except.pure, throw]

private theorem existsUnit {p : Unit → Prop} : (∃ x, p x) ↔ p () := ⟨fun ⟨(),h⟩ => h, fun h => ⟨(),h⟩⟩

theorem observed : (observe raw).check src out = .ok () ↔ Denotes src out raw := by
  simp only [observe,bindOk,existsUnit,requireOk,Denotes]
  constructor
  · rintro ⟨s,hs,t,ht,w,hw,ok,ver,old,ho,fresh,hf,ob,a,ha,b,hb,os,rel⟩
    exact ⟨s,t,w,old,fresh,a,b,hs,ht,hw,ok,ver,ho,hf,ob,ha,hb,os,rel⟩
  · rintro ⟨s,t,w,old,fresh,a,b,hs,ht,hw,ok,ver,ho,hf,ob,ha,hb,os,rel⟩
    exact ⟨s,hs,t,ht,w,hw,ok,ver,old,ho,fresh,hf,ob,a,ha,b,hb,os,rel⟩
end PackageSet
