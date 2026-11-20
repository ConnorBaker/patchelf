import Use
import Linked
import ObjectWitness
import SelectedSections
import SelectedRole
import CountsForRows
import RoleOutcome
open Patchelf.Elf ClassView MappedPathSet StoredNeeded
open Patchelf.Research Soname PathPublication
open RuntimePathStop NameWalk
namespace CountedStored
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq for PathNameMeaning

abbrev Objects := List (Nat × Nat × Option ByteArray) × List (Nat × List (List ObjectValue))
abbrev ObjKept (src out : ByteArray) := ∃ vals : Objects, initialObjects src = .ok vals ∧ initialObjects out = .ok vals
abbrev sectionClaims (f : Format) (dst raw : ByteArray) (v : View) (sec : Section) :=
  sec.kind = 6 → ∀ p, v.sections[sec.link]? = some p →
  ∀ rs, f.rows dst ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok rs →
    (rs.all fun (tag,i) => !pathTag tag || (p.file.bytes dst).extract i (i+raw.size+1) == raw.push 0) = true

def storeClaim (v : View) (src raw : ByteArray) (ws : Words) (n : Nat) (sec : Section) :
    Except String (PLift (sectionClaims v.format (emit src ws) raw v sec)) := do
  if dyn : sec.kind = 6 then
    let ⟨p,hp⟩ ← StoredNeeded.stored (v.sections[sec.link]?)
    let f := v.format
    let area : Span := ⟨sec.file.pos,sec.file.len/f.dynamic.size*f.dynamic.size⟩
    let ⟨rs,rows⟩ ← PathPublication.qualifyFields f src ws area n
    let ⟨bytes,predicted⟩ ← originalSpan src ws p.file
    let ⟨holds⟩ ← demand ((rs.all fun (tag,i) => !pathTag tag || bytes.extract i (i+raw.size+1) == raw.push 0) = true) "counted storage absent"
    return ⟨by
      intro _ q hq r hr
      obtain rfl := Option.some.inj (hp.symm.trans hq)
      obtain rfl := Except.ok.inj (rows.symm.trans hr)
      simpa only [predicted] using holds⟩
  else return ⟨fun h => False.elim (dyn h)⟩

abbrev Good (s : PathNameSource) (raw : ByteArray) (force : Bool) (out : ByteArray) :=
  ∃ t, pathNameSource out = .ok (some t) ∧ normalize t.meaning = someMeaning s.meaning (visible raw) force ∧
    policies t = policies s ∧ t.linked.all (linkedStored raw) = true

def realization (src raw : ByteArray) (force : Bool) (count : Nat) :
    Except String {r : PathNameSource × Words //
      pathNameSource src = .ok (some r.1) ∧ src ≠ emit src r.2 ∧
      MappedPathSet.stored src r.1 (if force then 15 else 29) (visible raw) true (some raw) = .ok (emit src r.2) ∧ Good r.1 raw force (emit src r.2) ∧
      checkRaw src r.1 raw force (emit src r.2) = .ok (emit src r.2)} := do
  let ⟨⟨s,ws⟩,input,changed,direct⟩ ← originalWords src raw force
  let ⟨nonempty⟩ ← demand ((visible raw).isEmpty = false) "empty visible prefix"
  let ⟨present⟩ ← demand (hasRequestRole s (visible raw) = true) "missing visible role"
  let ⟨hasRaw⟩ ← demand (hasRequestRole s raw = true) "missing raw role"
  let ⟨v,vold⟩ ← marked (view src)
  let ⟨seen⟩ ← PathPublication.qualifyObserved v src ws vold (some count)
  let fixed ← fixedPair v src ws vold seen.2.2
  let L := Objects.attach (RoleOutcome.left (visible raw) force)
  let R := Objects.attach RoleOutcome.right
  let ⟨sec⟩ ← qualifySectionsText L R count v src ws
  let ⟨roles⟩ ← collect (fun (w : World) => collect (fun o =>
    rolePairText L R count v src ws (countsForRows v src ws) w.2.1 o) w.2.2) fixed.worlds
  let ⟨objs⟩ ← Objects.qualify src ws s
  let ⟨payload⟩ ← collect (storeClaim v src raw ws count) v.sections.toList
  return ⟨(s,ws),input,changed,direct seen.1,by
    obtain ⟨_,_,l,r,a,b,rfl,rfl,va,vb,syms,links,worlds⟩ :=
      RoleWalk.reads_with_resources _ _ fixed.source fixed.output sec.toSectionsKeep sec.text roles
    obtain rfl := Option.some.inj (Except.ok.inj (l.symm.trans input))
    obtain ⟨links₁,worlds₁,keys⟩ := Objects.project links worlds
    obtain ⟨eq,policy⟩ := RoleOutcome.effects syms links₁ worlds₁
    have meaning : normalize b.meaning = someMeaning a.meaning (visible raw) force := by
      simpa only [setMeaning,someMeaning,nonempty,Bool.false_and,Bool.false_eq_true,if_false] using eq
    have saved := fromSections fixed.output r (fun x hx => payload x (by simpa using hx))
    have rel : retainChanged src (emit src ws) = .ok () := by
      obtain ⟨values,before,after⟩ := objs b l r (va.trans vb.symm) keys
      unfold retainChanged
      split
      · rfl
      · simp [seen.1,before,after,need,bind,Except.bind,pure,Except.pure]
    have checked : check src a (visible raw) force (emit src ws) true = .ok (emit src ws) := by
      simp [check,present,r,meaning,policy,rel,need,bind,Except.bind,pure,Except.pure]
    exact ⟨⟨b,r,meaning,policy,saved⟩,by
      unfold visible at checked
      unfold linkedStored at saved
      simp only [checkRaw,checked,bind,Except.bind,r,hasRaw,retainsCounted,saved,need,ite_true,pure,Except.pure]⟩⟩
end CountedStored
#print axioms CountedStored.realization
