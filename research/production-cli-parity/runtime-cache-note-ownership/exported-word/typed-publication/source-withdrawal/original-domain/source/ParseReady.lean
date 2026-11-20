import MovedParse
open Patchelf.Elf Patchelf.Elf.Encoder
namespace VersionSupport.MovedParse
private theorem step {x : Except String α} {k : α → Except String β}
    {a : α} (hx : x = .ok a) (rest : ∃ b, k a = .ok b) : ∃ b, (x >>= k) = .ok b := by
  simpa only [hx,bind,Except.bind] using rest
private def guardVal (p : Prop) [Decidable p] (_msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error _msg
private theorem guard_ok {p : Prop} [Decidable p] (hp : p) (msg : String) :
    guardVal p msg = .ok ⟨hp⟩ := by simp [guardVal,hp]

theorem encoding_ready (pre : EncodePreconditions t) :
    ∃ x, encoding? t pre.syncOk pre.spliceDisjoint = .ok x := by
  unfold encoding?
  apply step (guard_ok pre.identValid.head_size _)
  apply step (guard_ok ⟨pre.identValid.byte0,pre.identValid.byte1,pre.identValid.byte2,
    pre.identValid.byte3,pre.identValid.classByte,pre.identValid.dataByte⟩ _)
  apply step (guard_ok ⟨pre.headerFit_entry,pre.headerFit_phoff,pre.headerFit_shoff⟩ _)
  apply step (guard_ok (fun (i : Fin t.phdrs.size) => pre.phdrFit i.val i.isLt) _)
  apply step (guard_ok (fun (i : Fin t.sections.size) => And.intro (pre.sizeFit i.val i.isLt) (pre.shdrFit i.val i.isLt)) _)
  have nulls (i : Fin t.sections.size) (k : t.sections[i].type = Layout.ShType.SHT_NULL) :
      nullByteCount t.sections[i].content = 0 := by
    obtain ⟨_,_,_,h,z⟩ := pre.nullEmpty i i.isLt k
    simpa [h,nullByteCount] using z
  apply step (guard_ok nulls _)
  exact ⟨_,rfl⟩

theorem qualified_ready (valid : t.IsValid) (coh : t.dynStrszCoherent) (pre : EncodePreconditions t) :
    ∃ x, qualified t = .ok x := by
  obtain ⟨encoding,ok⟩ := encoding_ready pre
  unfold qualified
  apply step (guard_ok valid _)
  apply step (guard_ok coh _)
  apply step (guard_ok pre.spliceDisjoint _)
  exact step ok ⟨_,rfl⟩
end VersionSupport.MovedParse
#print axioms VersionSupport.MovedParse.qualified_ready
