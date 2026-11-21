import RoleLaw
import OutputFrame
import RepairRange
import CertifiedPlan
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement ClassView.NeededRoleRows VersionWord.Joint
namespace EarlierSource
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq for MappedVersym.Table
abbrev Nine (src dst path : ByteArray) (ps : List Names) := RoleRequest src dst (some (29,path)) ps pathStringTag

def Surface (src dst path : ByteArray) (ps : List Names) : Prop :=
  Nine src dst path ps ∧
  (∃spans, (noRuntimeCache src.size).run src = .ok ((),spans) ∧ (noRuntimeCache dst.size).run dst = .ok ((),spans)) ∧
  osPathPayloads src = .ok #[] ∧ osPathPayloads dst = .ok #[]

def whenChecked (src path : ByteArray) (ps : List Names) (o : Owner src) (ws : Words) (p : MixedStorage.File src ws) :
    Except String (PLift (checkElected (some o.source) (emit src ws) ps = .ok () → Surface src (emit src ws) path ps)) := do
  if eq : (o.source.meaning ps == p.target.meaning []) = true then
    let ⟨old,rd⟩ ← record (do (← view src).stringRoles src pathStringTag)
    let ⟨keep⟩ ← needProof (p.nine.map observePathRole = old.map (PathRoleValue.request (some (29,path)) ps ∘ observePathRole))
      "projected optional role name changes"
    let ⟨cache,os,os'⟩ ← Mixed.resources src ws
    return ⟨fun _ => ⟨⟨old,p.nine,rd,p.nineRead,keep⟩,cache,os,os'⟩⟩
  else return ⟨fun h => by simp [checkElected,p.elected,eq,need,bind,Except.bind] at h⟩

set_option linter.unusedSimpArgs false
def finishNames (src path : ByteArray) (ps : List Names) (o : Owner src) (ws : Words) :
    Except String (PLift (∀ out, finishWith src (emit src ws) (some o.source) ps = .ok out → Surface src out path ps)) := do
  let ⟨lic⟩ ← needProof (Licensed src ws []) "inconsistent initial schedule"
  let p ← MixedStorage.whole src ws o lic
  let ⟨rows,rs⟩ ← record (pure p.target.roles : Except String _)
  let [a,b] := rows | throw "expected two initial roles"
  let next ← record (words p.target.view.format ps (o.source.roles.map (·.requirements)) [a.requirements,b.requirements])
  let all := next.val ++ ws
  let ⟨together⟩ ← needProof (Licensed src all []) "inconsistent repaired schedule"
  let f ← MixedStorage.whole src all o together
  let ⟨fresh,qs⟩ ← record (pure f.target.roles : Except String _)
  let [c,d] := fresh | throw "expected two repaired roles"
  let ⟨n,oldNote,newNote⟩ ← NoteSelectors.checked src all
  let ⟨ok⟩ ← needProof (next.val.all (fun w => MappedVersym.pointerAllowed p.target.view [a.origin,b.origin] w.1) = true ∧
    (f.target.objectData == o.source.objectData) = true ∧
    (∀ r ∈ o.source.roles, r.definitions = []) ∧ o.source.roles.map (·.symbols.table?) = [c.symbols.table?,d.symbols.table?])
    "repair changes a retained object, symbol slot or pointer owner"
  let ⟨first⟩ ← whenChecked src path ps o ws p
  let ⟨last⟩ ← whenChecked src path ps o all f
  return ⟨by
    obtain ⟨i,j,pre⟩ := ofTwo p.elected (Except.ok.inj rs)
    obtain ⟨k,l,post⟩ := ofTwo f.elected (Except.ok.inj qs)
    have app : emit (emit src ws) next.val = emit src all := by simp [all,emit,List.foldr_append]
    rw [←app] at post newNote last
    intro out h
    unfold finishWith at h
    split at h
    next _ seen => exact (Except.ok.inj h) ▸ first seen
    next reason bad =>
      obtain ⟨fixed,rep,h⟩ := getBind h
      have exactRepair := frameRepair pre next.property (by simpa only [pre.first.origin,pre.second.origin] using ok.1)
        post ok.2.1 oldNote (RoleLaw.checked.mp newNote) ok.2.2.1 ok.2.2.2 rep
      subst fixed
      split at h
      · contradiction
      · simp only [pure_bind] at h
        obtain ⟨_,_,h⟩ := getBind h
        obtain ⟨_,_,h⟩ := getBind h
        obtain ⟨_,_,h⟩ := getBind h
        obtain ⟨u,ck,h⟩ := getBind h
        cases u; cases h
        exact last ck⟩
end EarlierSource
