import TailRepair
open Patchelf Elf ClassView StoredNeeded LoadTail
namespace TailFrame

/-- Independently acquired source and prewrite worlds and their finite byte equations. -/
structure Resources (src b : ByteArray) (ws : Words) (rs : List Span) (m : ProgramTableUse) where
  old : View × List LoadPages × Nat
  target : View × List LoadPages × Nat
  before : world src m 4096 = .ok old
  placement : world b m 4096 = .ok target
  bytes : ∀ s ∈ rs, ∀ j : Fin s.len, sameByte (point src old.2.1 (s.pos+j))
    (prospect b ws target.2.1 (s.pos+j)) = true

private theorem captured {a : Except String α} (h : a=.ok x) : marked a=.ok ⟨x,h⟩ := by cases h; rfl

/-- The historical header qualifier is complete on its own explicit structural resources. -/
theorem headerFrom (r : ModeVirtual.HeaderSource b ws) : ∃ frame, ModeVirtual.header b ws=.ok frame := by
  obtain ⟨f,enc,h,header,fit,names,inside,idKeep,hKeep,pKeep,sKeep⟩ := r
  subst h
  unfold ModeVirtual.header
  change ∃ frame, (marked (identify b) >>= _) = .ok frame
  rw [captured enc]
  dsimp only [Bind.bind,Except.bind]
  have inner : ∀ i : Fin (f.field b f.header 0 .shnum),
      (f.field b f.sectionTable (f.field b f.header 0 .shoff + i*f.field b f.header 0 .shentsize) .kind = 8 ∨
       f.field b f.sectionTable (f.field b f.header 0 .shoff + i*f.field b f.header 0 .shentsize) .offset +
       f.field b f.sectionTable (f.field b f.header 0 .shoff + i*f.field b f.header 0 .shentsize) .fileSize ≤ b.size) :=
    fun i => inside i i.isLt
  unfold Fields.Columns.Names at names
  rw [dif_pos fit.sizeFit,dif_pos fit.kind,dif_pos fit.ver,dif_pos fit.eh,dif_pos fit.ph,dif_pos fit.sh,
    dif_pos fit.names,dif_pos fit.pht,dif_pos fit.sht,dif_pos inner,dif_pos names,
    dif_pos idKeep,dif_pos hKeep,dif_pos pKeep,dif_pos sKeep]
  exact ⟨_,rfl⟩

theorem checked (r : Resources src b ws rs m) (frame : ModeVirtual.HeaderSource b ws) :
    ∃ pf, check src b ws rs m frame = .ok pf := by
  obtain ⟨⟨v,prior,o⟩,⟨v',later,o'⟩,before,placed,bytes⟩ := r
  unfold check
  rw [captured before,captured placed]
  dsimp only [bind,Except.bind]
  rw [dif_pos bytes]
  exact ⟨_,rfl⟩

theorem realizeFrom (rs : List Span) (original : originalSpans src=.ok rs)
    (support : ModeVirtual.HeaderSource b ws)
    (main : Resources src b ws rs .linuxMain) (opened : Resources src b ws rs .glibcOpened) :
    ∃ proof, realize src b ws=.ok ⟨emit b ws,proof⟩ := by
  obtain ⟨frame,header⟩ := headerFrom support
  obtain ⟨a,main⟩ := checked main frame
  obtain ⟨c,opened⟩ := checked opened frame
  simp only [realize,captured original,header,bind,Except.bind,main,opened,pure,Except.pure]
  exact ⟨⟨rs,original,a.down,c.down⟩,trivial⟩

private theorem mapOk (xs : List α) (f : α → Except String β) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  have a := List.mapM_subtype (l := xs.attach) (f := fun x => pure (g x.val)) (g := f)
    (fun x hx => (h x hx).symm)
  simpa only [List.unattach_attach,List.mapM_pure,List.map_subtype] using a.symm

def sourceWord (off : Span → Option Nat) (byte : Span → Nat → UInt8) (s : Span) : Option (Span × ByteArray) :=
  (off s).map fun i => (⟨i,s.len⟩, ⟨((List.range s.len).map (byte s)).toArray⟩)

theorem windowsFrom (rs : List Span) (off : Span → Option Nat) (byte : Span → Nat → UInt8)
    (old : world src .linuxMain 4096=.ok (v,oldLayers,oldAt))
    (placed : world b .linuxMain 4096=.ok (w,newLayers,newAt))
    (starts : ∀ s ∈ rs, initialOffset newLayers b.size s.pos=.ok (off s))
    (values : ∀ s ∈ rs, (off s).isSome=true → ∀ j<s.len, point src oldLayers (s.pos+j)=.ok (byte s j)) :
    windows src b rs = .ok ((rs.map (sourceWord off byte)).reduceOption.reverse) := by
  unfold windows
  rw [old,placed]
  dsimp only [bind,Except.bind]
  have row : ∀ s ∈ rs, (do
      let some i ← initialOffset newLayers b.size s.pos | return none
      let data ← (List.range s.len).mapM fun j => point src oldLayers (s.pos+j)
      return some ((⟨i,s.len⟩ : Span), (⟨data.toArray⟩ : ByteArray))) = .ok (sourceWord off byte s) := by
    intro s hs
    rw [starts s hs]
    cases ho : off s with
    | none => simp [sourceWord,ho,bind,Except.bind,pure,Except.pure]
    | some i =>
      have data := mapOk (List.range s.len) _ (byte s)
        (fun j hj => values s hs (by simp [ho]) j (List.mem_range.mp hj))
      simp [sourceWord,ho,bind,Except.bind,pure,Except.pure,data]
  have finished := mapOk rs _ (sourceWord off byte) row
  exact congrArg (fun (answer : Except String (List (Option (Span × ByteArray)))) =>
    answer >>= fun xs => pure xs.reduceOption.reverse) finished

theorem repairFrom (rs : List Span) (original : originalSpans src=.ok rs)
    (resources : windows src b rs=.ok ws)
    (support : ModeVirtual.HeaderSource b ws)
    (main : Resources src b ws rs .linuxMain) (opened : Resources src b ws rs .glibcOpened) :
    ∃ proof, repair src b=.ok ⟨emit b ws,proof⟩ := by
  simpa only [repair,original,resources,bind,Except.bind] using realizeFrom rs original support main opened

/-- End-to-end for proposed geometry. All inputs are decoded or licensed on src and b. -/
theorem fromOriginal (selected : view src=.ok v) (off : Span → Option Nat) (byte : Span → Nat → UInt8)
    (source : world src .linuxMain 4096=.ok (u,oldLayers,oldAt))
    (placed : world b .linuxMain 4096=.ok (w,newLayers,newAt))
    (starts : ∀ s ∈ intervals v src, initialOffset newLayers b.size s.pos=.ok (off s))
    (values : ∀ s ∈ intervals v src, (off s).isSome=true → ∀ j<s.len, point src oldLayers (s.pos+j)=.ok (byte s j))
    (schedule : ws=((intervals v src).map (sourceWord off byte)).reduceOption.reverse)
    (support : ModeVirtual.HeaderSource b ws) (main : Resources src b ws (intervals v src) .linuxMain)
    (opened : Resources src b ws (intervals v src) .glibcOpened) :
    ∃ proof, repair src b=.ok ⟨emit b ws,proof⟩ := by
  subst ws
  apply repairFrom (intervals v src) _ (windowsFrom _ off byte source placed starts values) support main opened
  simp [originalSpans,selected,bind,Except.bind,pure,Except.pure]

end TailFrame
