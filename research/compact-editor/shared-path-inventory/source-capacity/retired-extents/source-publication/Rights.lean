import WheelStage
open Editor Header Dynamic
open private Image Image.ss Image.metadata Image.strtab Image.placementReads Reference detached retire from Editor.Dynamic
namespace Released

def rights (f : Image) (before : List Area) :=
  before ++ (Image.metadata f ++ (Image.ss f).toList.filterMap (fun s => if s.kind == 8 then none else some s.file))

def Framed (file out : ByteArray) (areas : List Area) := file.size ≤ out.size ∧
  ∀ a ∈ areas, a.stop ≤ file.size → a.bytes out = a.bytes file

theorem detachedFrame {v f src mid rs req before trim} (chosen : detached v f src mid rs req before = some trim) :
    Framed mid (emit mid (trim.map fun (i,b) => ((Image.strtab v).file.pos+i,b))) (rights f before) := by
  refine ⟨Fit.emit_grows ..,?_⟩
  intro a member bound
  unfold detached at chosen
  generalize next : (Image.placementReads f mid).toOption = decision at chosen
  cases decision with
  | none => simp [guard,Bind.bind,Option.bind] at chosen; split at chosen <;> contradiction
  | some pair =>
    obtain ⟨memory,after⟩ := pair
    let occupied := Image.metadata f ++ (Image.ss f).toList.filterMap (fun s => if s.kind == 8 then none else some s.file)
    let areas := before ++ after ++ occupied
    let ws := retire v src areas rs req true
    let positioned := ws.map fun (i,b) => ((Image.strtab v).file.pos+i,b)
    by_cases apart : (!(Image.strtab v).file.overlaps (Image.strtab f).file) = true
    · by_cases ok : preserves mid areas positioned = true
      · have kept := ok
        dsimp only [positioned,ws,areas,occupied] at kept
        have eq : ws = trim := by simpa only [guard,Bind.bind,Option.bind,apart,kept,Pure.pure,ite_true,Option.some.injEq] using chosen
        subst trim
        apply OldStorage.emit_keeps _ positioned areas _ ok _ bound
        change a ∈ before ++ occupied at member
        simp only [areas,List.mem_append] at member ⊢
        exact member.elim (Or.inl ∘ Or.inl) Or.inr
      · dsimp only [positioned,ws,areas,occupied] at ok
        simp only [guard,Bind.bind,Option.bind,apart,ok,ite_true,ite_false,reduceCtorEq] at chosen
    · simp [guard,Bind.bind,Option.bind,apart] at chosen
end Released
#print axioms Released.detachedFrame
