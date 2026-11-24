import Parsed
import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header
open private unique mapped require from Editor.Dynamic
namespace OriginalHeader

private theorem elected {xs : List α} {why x} (h : unique xs why = .ok x) : xs = [x] := by
  cases xs with
  | nil => contradiction
  | cons a xs => cases xs with
    | nil => cases h; rfl
    | cons y ys => contradiction

private theorem sourceMapping {ps : Array Entry} {pos va len : Nat} {fileOwner memOwner : Entry}
    (positive : len > 0)
    (fsel : unique ((ps.toList.filter (·.kind == 1)).filter fun p => p.file.overlaps ⟨pos,len⟩) "ambiguous file header or PHT" = .ok fileOwner)
    (msel : mapped ps ⟨va,len⟩ = .ok (memOwner,pos)) :
    ∃ d, fileOwner ∈ ps ∧ fileOwner.kind = 1 ∧ fileOwner.file.pos+d = pos ∧
      fileOwner.va+d = va ∧ d+len ≤ fileOwner.file.len ∧ fileOwner.file.len ≤ fileOwner.extent := by
  unfold mapped at msel
  cases e : unique (ps.toList.filter fun p => p.kind == 1 && (Area.mk va len).overlaps ⟨p.va,p.extent⟩) "missing or ambiguous runtime LOAD" with
  | error err => simp [e,bind,Except.bind] at msel
  | ok m =>
    by_cases backed : ((Area.mk m.va m.file.len).covers ⟨va,len⟩ && m.file.len ≤ m.extent) = true
    · simp only [e,bind,Except.bind,require,backed,↓reduceIte,pure,Except.pure] at msel
      simp [Area.covers,Area.stop] at backed
      have back : m.va ≤ va ∧ va+len ≤ m.va+m.file.len := ⟨backed.1.1,of_decide_eq_true backed.1.2⟩
      have position : m.file.pos+(va-m.va) = pos := by
        change Except.ok (ε := String) (m,m.file.pos+(va-m.va)) = .ok (memOwner,pos) at msel
        exact congrArg Prod.snd (Except.ok.inj msel)
      have inMemory : m ∈ ps.toList.filter (fun p => p.kind == 1 && (Area.mk va len).overlaps ⟨p.va,p.extent⟩) := by rw [elected e]; simp
      obtain ⟨inPs,what⟩ := List.mem_filter.mp inMemory
      have k : m.kind = 1 := beq_iff_eq.mp ((Bool.and_eq_true_iff.mp what).1)
      have inFile : m ∈ (ps.toList.filter (·.kind == 1)).filter fun p => p.file.overlaps ⟨pos,len⟩ := by
        simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq,Area.overlaps,Area.stop,decide_eq_true_eq]; exact ⟨⟨inPs,k⟩,⟨⟨by omega,positive⟩,decide_eq_true (by omega)⟩,decide_eq_true (by omega)⟩
      rw [elected fsel] at inFile
      have eq : m = fileOwner := by simpa using inFile
      subst fileOwner
      exact ⟨va-m.va,by simpa using inPs,k,position,by omega,by omega,backed.2⟩
    · simp [e,bind,Except.bind,require,backed] at msel

theorem previous (src head : ByteArray) (tableArea : Area) (ps : Array Entry) (a : Area)
    (va page : Nat) (owner memory : Entry) (read : table src head true = .ok (tableArea,ps))
    (selectedPage : pageSizes.reverse.find? (compatible ps) = some page)
    (positive : 0 < a.len)
    (fsel : unique ((ps.toList.filter (·.kind == 1)).filter fun p => p.file.overlaps a) "ambiguous file header or PHT" = .ok owner)
    (msel : mapped ps ⟨va,a.len⟩ = .ok (memory,a.pos))
    (old : (owner.file.covers a && owner.info &&& 4 != 0 &&
       (ps.toList.filter (·.kind == 1)).all (fun p => p.base == owner.base || p.extent == 0 ||
         (p.va+p.extent-1)/page < va/page || (va+a.len-1)/page < p.va/page)) = true) :
    pageSizes.all (fun q => !compatible ps q || filePagesWith ps q (fun flags => flags &&& 4 != 0) a.pos va a.len) = true := by
  obtain ⟨d,inPs,k,pos,addr,fit,mem⟩ := sourceMapping positive fsel msel
  obtain ⟨pre,after,split⟩ := Array.mem_iff_append.mp inPs
  have distinct := distinctBases read
  obtain ⟨⟨_,rd⟩,prior⟩ := Bool.and_eq_true_iff.mp old |>.imp_left Bool.and_eq_true_iff.mp
  rw [split] at distinct selectedPage prior ⊢
  rw [←pos,←addr]
  apply formerPages pre after owner d a.len page selectedPage positive k rd fit mem
  intro p member kind extent
  have no : owner.base ∉ after.toList.map Entry.base := by
    simp [List.nodup_append] at distinct
    grind
  have other : p.base ≠ owner.base := fun e => no (e ▸ List.mem_map_of_mem (f := Entry.base) (by simpa using member))
  have pr := List.all_eq_true.mp prior p (by simp [member,kind])
  simpa [other,show p.extent ≠ 0 by omega,addr] using pr
end OriginalHeader
#print axioms OriginalHeader.previous
