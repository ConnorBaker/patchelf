import GrowthLinked
open Patchelf.Elf ClassView StoredNeeded
open FixedOrigin.Version
namespace FixedOrigin.Objects

def zeroShortcut (layers : List LoadPages) (s : Span) : Bool :=
  match layers.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) with
  | none => false
  | some page => page.readable && page.zeroVA.pos ≤ s.pos && s.pos+s.len ≤ page.zeroVA.pos+page.zeroVA.len

theorem payload_shortcut (v : View) (src : ByteArray) (layers : List LoadPages) (s : Span) :
    objectPayload v src layers s =
      if zeroShortcut layers s then pure (s.len,none) else do
        let bytes ← v.runtimeBytes (some layers) src s.pos s.len
        return (s.len,if bytes.data.all (· == 0) then none else some bytes) := by
  cases h : layers.reverse.find? (fun p => p.fileVA.overlaps s || p.zeroVA.overlaps s) <;>
    simp [objectPayload,zeroShortcut,h]

def Output.mapped (q : Output dst) (v : View) (layers : List LoadPages) (s : Span) :
    Except String {raw // v.runtimeBytes (some layers) dst s.pos s.len = .ok raw} := do
  let ⟨off,origin⟩ ← match h : pageOrigin layers s with
    | none => throw "split mapped object read"
    | some off => pure (⟨off,h⟩ : {off // pageOrigin layers s = some off})
  let ⟨fit⟩ ← ensure (off+s.len ≤ q.size) "unbacked projected object read"
  let ⟨raw,read⟩ ← q.window ⟨off,s.len⟩
  have root : v.runtimeOrigin (some layers) dst s.pos s.len = .ok ⟨off,s.len⟩ := by
    simp [View.runtimeOrigin,origin,q.bound,fit,need,pure,Except.pure,bind,Except.bind]
  return ⟨raw,by simp [View.runtimeBytes,root,read,pure,Except.pure]⟩

def Output.payload (q : Output dst) (v : View) (layers : List LoadPages) (s : Span) :
    Except String {value // objectPayload v dst layers s = .ok value} := do
  if zero : zeroShortcut layers s then
    return ⟨(s.len,none),by rw [payload_shortcut,if_pos zero]; rfl⟩
  else
    let ⟨raw,read⟩ ← Output.mapped q v layers s
    return ⟨(s.len,if raw.data.all (· == 0) then none else some raw),by
      rw [payload_shortcut,if_neg zero,read]; rfl⟩

def single (v : View) (src : ByteArray) (layers : List LoadPages) (obj : ObjectLocation) : Except String ObjectValue := do
  return (obj.table,obj.symbol,obj.file.map (·.bytes src),← objectPayload v src layers obj.memory)

def Output.single (q : Output dst) (v : View) (layers : List LoadPages) (obj : ObjectLocation) :
    Except String {value // single v dst layers obj = .ok value} := do
  let file ← match h : obj.file with
    | none => pure (⟨none,by simp [h]⟩ : {b // obj.file.map (·.bytes dst) = b})
    | some area => do
      let ⟨fit⟩ ← ensure (area.pos+area.len ≤ q.size) "unbacked declared object"
      let ⟨raw,read⟩ ← q.window area
      pure ⟨some raw,by simp [h,read]⟩
  let ⟨payload,read⟩ ← Output.payload q v layers obj.memory
  return ⟨(obj.table,obj.symbol,file.val,payload),by simp [FixedOrigin.Objects.single,file.property,read,pure,Except.pure,bind,Except.bind]⟩

def pair (src : ByteArray) (q : Output dst) (old new : View)
    (left right : List LoadPages) (a b : ObjectLocation) :
    Except String (PLift (single old src left a = single new dst right b)) := do
  let ⟨before,read⟩ ← marked (single old src left a)
  let ⟨after,seen⟩ ← Output.single q new right b
  let ⟨same⟩ ← ensure (after = before) "changed projected object identity or payload"
  return ⟨read.trans (same ▸ seen).symm⟩

end FixedOrigin.Objects
#print axioms FixedOrigin.Objects.pair
