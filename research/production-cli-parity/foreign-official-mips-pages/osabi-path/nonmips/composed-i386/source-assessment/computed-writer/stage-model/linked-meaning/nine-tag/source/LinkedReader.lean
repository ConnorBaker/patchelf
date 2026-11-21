import MappedPath
open Patchelf Elf ClassView StoredNeeded I386Insertion I386Image
namespace I386Image
set_option maxHeartbeats 600000
private local instance : DecidableEq Span := fun a b => by cases a; cases b; simp only [Span.mk.injEq]; infer_instance
private local instance : DecidableEq ClassView.Section := fun a b => by
  cases a; cases b; simp only [ClassView.Section.mk.injEq]; infer_instance

private def takeOpt (x : Option α) (why : String) : Except String {a // x=some a} :=
  match x with | some v => .ok ⟨v,rfl⟩ | none => .error why

/-- Physically re-elect section names using the source-assigned shstrtab bytes. -/
def Model.namesAt (p : Model) (f : p.Frame) : Except String {names : ByteArray //
    ∀ (key : String) s, p.v.sections.find? (fun row => (StringTable.mk names).lookup row.name == some key.toUTF8)=some s →
      p.v.section p.out key=.ok s} := do
  let ⟨ns,nsAt⟩ ← takeOpt (p.v.sections[p.v.names]?) "missing projected section-name table"
  let ⟨owner⟩ ← demand (ns.kind=3) "section-name table type"
  let old := oldAt p.cut p.advance ns.file.pos
  let q : Span := ⟨old,ns.file.len⟩
  let ⟨ok⟩ ← demand (physical p.cut p.advance old=ns.file.pos ∧ old+ns.file.len≤p.src.size ∧ Window p.cut p.advance p.move q)
    "unsupported section-name table origin"
  let names := ModeVersions.assignedWindow p.src p.ws q ok.2.1
  have bytes : ns.file.bytes p.out=names := by
    have h := projected p.src p.ws f.install q ok.2.1 ok.2.2
    change (Span.mk (physical p.cut p.advance old) ns.file.len).bytes p.out=names at h
    rw [ok.1] at h; exact h
  return ⟨names, fun key s found => by simp only [View.section,nsAt,owner,beq_self_eq_true,ite_true,pure_bind,bytes,found]; rfl⟩

/-- One selected mapped origin and a complete nominal row extent allow both
    actual readers to consume the same row scan. The fresh named section and
    its numeric sh_link still elect their own file spans. -/
def Model.linked (p : Model) (f : p.Frame) (w : Geometry p) (rows : Array (Nat × Nat))
    (seen : p.v.activeRuntimeRows p.out w.ext.pos w.ext.len (some w.pages)=.ok rows) :
    Except String (PLift (∀ enrolled, p.v.dynamicStrings p.out enrolled = refStrings p.move.payload rows enrolled)) := do
  let ⟨names,lookup⟩ ← p.namesAt f
  let pick := fun (k : String) => p.v.sections.find? (fun s => (StringTable.mk names).lookup s.name == some k.toUTF8)
  let ⟨dyn,d⟩ ← takeOpt (pick ".dynamic") "no projected .dynamic"
  let ⟨pool,k⟩ ← takeOpt (pick ".dynstr") "no projected .dynstr"
  let ⟨sections⟩ ← demand (dyn.kind=6 ∧ pool.kind=3 ∧ (p.v.sections[dyn.link]? == some pool)=true ∧ pool.file=⟨p.move.file.pos,p.move.payload.size⟩)
    "linked string section election differs"
  let ⟨a,origin,_⟩ ← p.origin f w w.ext.pos w.ext.len
  let stride := p.v.format.dynamic.size
  let ⟨physical⟩ ← demand (dyn.file=⟨a,w.ext.len⟩ ∧ w.ext.len % stride=0) "linked and mapped DYNAMIC extents differ"
  have full := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero physical.2)
  have read : p.v.format.rows p.out dyn.file=.ok rows := by
    unfold View.activeRuntimeRows at seen
    dsimp only at seen
    rw [full,origin] at seen
    simpa only [physical.1,bind_pure] using seen
  return ⟨by
    intro enrolled
    obtain ⟨dk,pk,link,span⟩ := sections
    have dy := lookup ".dynamic" dyn d
    have po := lookup ".dynstr" pool k
    simp [View.dynamicStrings,dy,po,dk,pk,link,read,span,p.payload f,
    bind,Except.bind,pure,Except.pure]⟩
end I386Image
