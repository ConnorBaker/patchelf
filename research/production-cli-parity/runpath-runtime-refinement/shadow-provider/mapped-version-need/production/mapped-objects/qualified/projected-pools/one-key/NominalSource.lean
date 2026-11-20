import NominalSpelling
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.ClassView
open Patchelf.Elf.NeededReplacement Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint

def fieldsAt (rows : List (Nat × Span)) (tag : Nat) :
    Except String {s // rows.filter (fun r => r.1 == tag) = [(tag,s)]} := do
  match h : rows.filter (fun r => r.1 == tag) with
  | [(t,s)] =>
    if ht : t=tag then return ⟨s,ht ▸ h⟩
    throw "different nominal string tag"
  | _ => throw "expected one nominal string tag"

private def present (v : Option α) (why : String) : Except String {x // v = some x} :=
  match v with | some x => .ok ⟨x,rfl⟩ | none => .error why

def nominalSites (src : ByteArray) (ws : Words) (valid : Licensed src ws []) : Except String
    {v : Format × List Site // contents (select (emit src ws).size) (emit src ws) = .ok (v,none)} := do
  let ⟨(v,pg,se),h⟩ ← contents_replay (tables src.size) src ws
  let ⟨di,first⟩ ← record (uniqueIndex v.segments (·.kind == 2) "PT_DYNAMIC")
  let f := v.format
  let ph := pg di
  let ⟨dyn,initial⟩ ← record (v.backingWith src.size pg (ph .address) (ph .fileSize))
  let ⟨geom⟩ ← needProof ((dyn.pos == ph .offset && dyn.len%f.dynamic.size == 0) = true) "invalid nominal dynamic extent"
  let ⟨rows,r⟩ ← contents_replay (dynamicRows f dyn.pos (dyn.len/f.dynamic.size)) src ws
  let ⟨si,idx⟩ ← record (uniqueIndex v.sections (dynamicShape v (ph .address) dyn rows) "SHT_DYNAMIC active prefix")
  let ⟨sh,sr⟩ ← present v.sections[si]? "absent nominal dynamic section"
  let ⟨caps⟩ ← needProof ((decide ((rows.length+1)*f.dynamic.size ≤ dyn.len) &&
    decide ((rows.length+1)*f.dynamic.size ≤ sh.file.len)) = true) "invalid nominal capacity"
  let ⟨pool,lk⟩ ← present v.sections[sh.link]? "absent nominal string table"
  let ⟨st⟩ ← needProof ((pool.kind == 3 && pool.file.within src.size) = true) "invalid nominal linked pool"
  let ⟨s5,t5⟩ ← fieldsAt rows 5
  let ⟨s10,t10⟩ ← fieldsAt rows 10
  let ⟨codes⟩ ← needProof (Licensed src ws [s5,s10]) "changed string address or width"
  let ⟨rt,resolve⟩ ← record (v.backingWith src.size pg (f.read (s5.bytes src) 0 s5.len)
    (f.read (s10.bytes src) 0 s10.len))
  let ⟨profile⟩ ← needProof (rows.any (fun r => r.1 == 0x6fffffff || r.1 == 0x6ffffffe) = false ∧
    rt.pos+rt.len ≤ src.size ∧ pool.file.pos+pool.file.len ≤ src.size) "expected nominal path without GNU tables"
  let rtp := poolCells src ws rt
  let sp := poolCells src ws pool.file
  let sites := rows.filterMap fun (tag,w) =>
    if tag == 1 then some (⟨false,w,⟨rtp⟩,⟨sp⟩⟩ : Site) else none
  return ⟨(f,sites),by
    have five := emit_read codes (s := s5) (by simp)
    have ten := emit_read codes (s := s10) (by simp)
    have rr : v.backingWith (emit src ws).size pg (f.read (s5.bytes (emit src ws)) 0 s5.len)
        (f.read (s10.bytes (emit src ws)) 0 s10.len) = .ok rt := by rw [emit_size,five,ten]; exact resolve
    have n := nominal_select (bs := emit src ws) (v := v) (pg := pg) (sec := se) (dyn := dyn)
      (rt := rt) (rows := rows) (s5 := s5) (s10 := s10) (by simpa only [emit_size] using h)
      first (by simpa only [emit_size] using initial) geom r idx sr caps lk
      (by simpa only [emit_size] using st) t5 t10 rr profile.1
    simpa only [poolCells_emitted valid profile.2.1,poolCells_emitted valid profile.2.2] using n⟩
end VersionWord.Joint
