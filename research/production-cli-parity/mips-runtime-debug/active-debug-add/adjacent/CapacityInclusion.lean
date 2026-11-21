import DefaultFit
namespace Patchelf.Elf.ClassView.DebugCapacityProof
theorem oldRefusesOne (f : Format) (size : table.len = (rows.size+1)*f.dynamic.size) :
    (f.placeRow src table rows none 21 0 words).isOk = false := by
  have pos : 0 < f.dynamic.size := by cases f with | mk w e => cases w <;> cases e <;> decide +kernel
  have cap : ¬rows.size+1 < table.len/f.dynamic.size := by
    rw [size,Nat.mul_div_cancel _ pos]; omega
  simp [Format.placeRow,Format.checkSpare,need,cap,bind,Except.bind,throw,Except.isOk,Except.toBool]

theorem included {src out : ByteArray} (old : previous src = .ok out) :
    addMipsDebugTag src = .ok out := by
  unfold addMipsDebugTag previous at *
  cases hv : view src <;> simp only [hv,bind,Except.bind] at old ⊢
  · contradiction
  rename_i v
  cases hd : v.section src ".dynamic" <;> simp only [hd] at old ⊢
  · contradiction
  rename_i d
  cases hr : v.format.rows src d.file <;> simp only [hr] at old ⊢
  · contradiction
  rename_i rows
  cases hw : v.debugTables src d <;> simp only [hw] at old ⊢
  · contradiction
  rename_i ws
  by_cases identity : (activeDebug rows && ws.all (fun r => r.2.all Prod.fst)) = true
  · simpa only [identity,ite_true] using old
  · simp only [identity] at old ⊢
    cases ok : need (!activeDebug rows && ws.all (fun r => r.2.all (fun (seen,shared) => !seen && shared)))
      "debug insertion requires a common DYNAMIC table" <;> simp only [ok] at old ⊢
    · contradiction
    cases hp : v.section src ".dynstr" <;> simp only [hp] at old ⊢
    · contradiction
    rename_i pool
    cases orig : originalFit v src d pool d.file <;> simp only [orig] at old
    · contradiction
    cases p : v.format.placeRow src d.file rows none 21 0 [] <;> simp only [p] at old
    · contradiction
    by_cases size : d.file.len = (rows.size+1)*v.format.dynamic.size
    · have no := oldRefusesOne (src:=src) (words:=[]) v.format size
      rw [p] at no; contradiction
    · simpa only [beq_eq_false_iff_ne.mpr size,Bool.false_eq_true,ite_false,defaultFit,orig,pure,
        Except.pure,p] using old
#print axioms included
end Patchelf.Elf.ClassView.DebugCapacityProof
