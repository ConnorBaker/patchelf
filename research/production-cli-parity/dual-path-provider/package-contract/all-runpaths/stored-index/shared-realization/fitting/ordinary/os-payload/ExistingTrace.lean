import FittedPayload
import Patchelf.Elf.SourceInsertion.QueryTrace
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage Fields.Columns
namespace PackageRpath.Payload

/-- The normal constructor already protects the three windows used for direct view election. -/
theorem headerTrace (o : Original src) (r : Rights src originalWords refs linked) :
    r.trace = ⟨0,16⟩ :: headerWindows src o.format := by
  have run := r.roots
  simp only [tables,bind_read,fetch,lift_read,guardQ,Pure.pure,give,Except.ok.injEq,
    Prod.mk.injEq] at run
  obtain ⟨v0,xs0,ys0,first0,h0,join0⟩ := run
  obtain ⟨f,xs1,ys1,first1,h1,join1⟩ := h0
  obtain ⟨hdr,xs2,ys2,first2,h2,join2⟩ := h1
  obtain ⟨u,xs3,ys3,first3,h3,join3⟩ := h2
  obtain ⟨progs,xs4,ys4,first4,h4,join4⟩ := h3
  obtain ⟨sects,xs5,ys5,first5,h5,join5⟩ := h4
  obtain ⟨v,xs6,ys6,vview,ret,join6⟩ := h5
  obtain ⟨_,_,_,pg,⟨rfl,rfl⟩,rfl⟩ := first4
  obtain ⟨_,_,_,sg,⟨rfl,rfl⟩,rfl⟩ := first5
  have orig : identify src = .ok f := by
    have id := first1.1
    rw [←first0.1] at id
    simpa only [Span.bytes,Nat.zero_add,identify_prefix (show 7≤16 by decide)] using id
  have eq := Except.ok.inj (orig.symm.trans o.encoding)
  subst f
  have head := o.backed ⟨0,o.format.header.size⟩ (by simp [windows,headerWindows])
  have columns (k : Slot) : o.format.field hdr o.format.header 0 k = hrow src o.format k := by
    rw [←first2.1]
    exact o.format.field_bytes _ _ 0 head k
  rw [join0,join1,join2,join3,join4,join5,join6,←first0.2,first1.2,←first2.2,
    first3.2,pg.2,sg.2,vview.2,←ret.2]
  simp [headerWindows,Payload.progs,Payload.sects,columns]
/-- For the actual fitting constructor, enrolling metadata a second time cannot change
    its byte permissions. The only additional publication spans are the OS payloads. -/
theorem sameLicense (o : Original src) (r : Rights src [] refs linked) (ws : Words)
    (extra : List Span) :
    Licensed src ws (Fitting.frame r (o.reads ++ extra)) ↔
    Licensed src ws (Fitting.frame r (payloadSpans o.v ++ extra)) := by
  have member (s : Span) :
      s ∈ Fitting.frame r (o.reads ++ extra) ↔ s ∈ Fitting.frame r (payloadSpans o.v ++ extra) := by
    simp only [Fitting.frame,Action.fieldSupport,Original.reads,windows,headerTrace o r,List.mem_append,
      List.mem_cons]
    grind only
  exact ⟨fun h => ⟨h.1,fun s hs => h.2 s ((member s).mpr hs)⟩,
    fun h => ⟨h.1,fun s hs => h.2 s ((member s).mp hs)⟩⟩

theorem onAssignments (o : Original src) (r : Rights src [] refs linked) (ws : Words)
    (extra : List Span) (lic : Licensed src ws (Fitting.frame r (payloadSpans o.v ++ extra))) :
    Observed src (emit src ws) :=
  o.retained emit_size fun _ hs =>
    emit_read ((sameLicense o r ws extra).mpr lic)
      (List.mem_append_right _ (List.mem_append_left _ hs))
end PackageRpath.Payload
#print axioms PackageRpath.Payload.headerTrace
#print axioms PackageRpath.Payload.onAssignments
