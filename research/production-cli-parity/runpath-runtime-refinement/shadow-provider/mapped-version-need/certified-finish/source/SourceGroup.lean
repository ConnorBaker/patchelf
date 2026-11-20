import GroupTransport
import MappedTableCapture
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace VersionWord
local instance : DecidableEq Span := fun a b => by cases a; cases b; simp only [Span.mk.injEq]; infer_instance

private def present (o : Option α) : Except String {x // o = some x} :=
  match o with | some x => pure ⟨x,rfl⟩ | none => throw "requested provider is absent from the mapped pool"

private def tagged (rows : Array (Nat × Nat)) : Except String
    {addr // rows.filter (·.1 == 0x6ffffffe) = #[(0x6ffffffe,addr)]} := do
  let a := rows.filter (·.1 == 0x6ffffffe)
  let some (_,va) := a[0]? | throw "no mapped VERNEED"
  if h : a = #[(0x6ffffffe,va)] then return ⟨va,h⟩
  throw "ambiguous mapped VERNEED"

structure Group (v : View) (src : ByteArray) (layers : List LoadPages) (origin : Nat)
    (ws : Words) (name : ByteArray) where
  pos : Nat
  pool : ByteArray
  req : Nat × List Auxiliary
  read : MappedRequirements.atRole v (emit src ws) layers origin = .ok [⟨site pos ⟨pool⟩,name,req⟩]

/-- All evidence is elected from the pre-repair file and its proposed words. -/
def certifyGroup (t : MappedTableFrame.Source v src layers origin frame)
    (ws : Words) (name : ByteArray) : Except String (Group v src layers origin ws name) := do
  if table : Licensed src ws frame then
    let rows := t.rows
    let pool := t.pool.bytes src
    have selected : v.mappedStringTable src layers origin = .ok (rows,t.address,pool) := MappedTableFrame.replay (ws := []) t (MappedTableFrame.emptyLicense table)
    have same := MappedTableFrame.same t table
    let ⟨va,tag⟩ ← tagged rows
    let ⟨s,hdr⟩ ← marked (v.runtimeOrigin (some layers) src va 16)
    let pos := s.pos
    let site := VersionWord.site pos ⟨pool⟩
    let ⟨(req,reads),rq⟩ ← marked ((requirement v.format ⟨pos,src.size-pos⟩ site).run src)
    let ⟨code,chosen⟩ ← present (site.choose (name,name))
    if f : v.format.wide = false ∧ v.format.msb = false then
      have fmt : v.format = ⟨false,false⟩ := by cases h : v.format; simp [h] at f; simp [f]
      if header : s.len = 16 then
        have head : v.runtimeOrigin (some layers) src va 16 = .ok ⟨pos,16⟩ := by
          rw [hdr,← header]
        if valid : (va%4 == 0 && va+16 ≤ 2^32) = true ∧
            (reads.all (fun s => s.pos ≥ pos && (v.runtimeOrigin (some layers) src (va+(s.pos-pos)) s.len).toOption == some s)) = true ∧
            v.format.read src (pos+12) 4 = 0 ∧ Licensed src ws (⟨pos+12,4⟩ :: reads) ∧
            ∃ w ∈ ws, w = (site.word,encode v.format 4 code) then
          return ⟨pos,pool,req,oneGroup_after fmt selected same tag valid.1 head rq
            (List.all_eq_true.mp valid.2.1) valid.2.2.1 valid.2.2.2.1 chosen (by simpa using valid.2.2.2.2)⟩
  throw "outside the licensed one-group provider profile"

def certified (v : View) (src : ByteArray) (layers : List LoadPages) (origin : Nat)
    (ws : Words) (name : ByteArray) : Except String (Group v src layers origin ws name) := do
  let ⟨_,s⟩ ← MappedTableFrame.capture v src layers origin
  certifyGroup s ws name

end VersionWord
