import Use
import Linked
import SelectedCheck
open Patchelf.Elf ClassView MappedPathSet StoredNeeded
open Patchelf.Research Soname PathPublication StoredObservation
open RuntimePathStop NameWalk
namespace CountedStored
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance ReflBEq for PathNameMeaning

abbrev visible (r : ByteArray) := r.extract 0 (r.data.findIdx (· == 0))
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
    let ⟨holds⟩ ← require ((rs.all fun (tag,i) => !pathTag tag || bytes.extract i (i+raw.size+1) == raw.push 0) = true)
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
      rawSpelling src r.1 raw force = .ok (emit src r.2) ∧ Good r.1 raw force (emit src r.2) ∧
      checkRaw src r.1 raw force (emit src r.2) = .ok (emit src r.2)} := do
  let ⟨⟨s,ws⟩,input,direct,changed⟩ ← existing src raw force
  let ⟨nonempty⟩ ← require ((visible raw).isEmpty = false)
  let ⟨present⟩ ← require (hasRequestRole s (visible raw) = true)
  let ⟨v,vold⟩ ← marked (view src)
  let ⟨seen⟩ ← PathPublication.qualifyObserved v src ws vold (some count)
  let fixed ← fixedPair v src ws vold seen.2.2
  let ⟨sec⟩ ← qualifySectionsText (RoleOutcome.left (visible raw) force) RoleOutcome.right count v src ws
  let ⟨roles⟩ ← collect (fun (w : World) => collect (fun o =>
    rolePairText (RoleOutcome.left (visible raw) force) RoleOutcome.right count v src ws (countsForRows v src ws) w.2.1 o) w.2.2) fixed.worlds
  let ⟨payload⟩ ← collect (storeClaim v src raw ws count) v.sections.toList
  return ⟨(s,ws),input,changed,direct,by
    obtain ⟨_,_,l,r,a,b,rfl,rfl,syms,links,worlds⟩ :=
      RoleWalk.reads_of_steps _ _ fixed.source fixed.output sec.toSectionsKeep sec.text roles
    obtain rfl := Option.some.inj (Except.ok.inj (l.symm.trans input))
    obtain ⟨eq,policy⟩ := RoleOutcome.effects syms links worlds
    have meaning : normalize b.meaning = someMeaning a.meaning (visible raw) force := by
      simpa only [setMeaning,someMeaning,nonempty,Bool.false_and,Bool.false_eq_true,if_false] using eq
    have saved := fromSections fixed.output r (fun x hx => payload x (by simpa using hx))
    have rel : retainChanged src (emit src ws) = .ok () := by
      unfold retainChanged; split <;> first | rfl | exact seen.1
    have checked : check src a (visible raw) force (emit src ws) true = .ok (emit src ws) := by
      simp [check,present,r,meaning,policy,rel,need,bind,Except.bind,pure,Except.pure]
    exact ⟨⟨b,r,meaning,policy,saved⟩,by
      unfold visible at checked
      unfold linkedStored at saved
      simp only [checkRaw,checked,bind,Except.bind,r,saved,need,ite_true,pure,Except.pure]⟩⟩
end CountedStored
#print axioms CountedStored.realization
