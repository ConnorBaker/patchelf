import NotePrefix
open Patchelf.Elf ClassView StoredNeeded CacheRoles
open ResolutionCache.Projection

private def sec (kind pos len link : Nat) : ClassView.Section := ⟨0,kind,⟨pos,len⟩,0,link⟩
private def vw (xs : Array ClassView.Section) : View := ⟨⟨true,false⟩,3,0,⟨0,0⟩,⟨0,0⟩,⟨128,384⟩,xs,#[]⟩
private def needAt (pos link : Nat) := sec 0x6ffffffe pos 16 link
private def pool := sec 3 64 1 0
private def old := vw #[needAt 0 4,sec 7 48 0 0,needAt 0 4,needAt 16 4,pool]
private def new := vw #[needAt 0 3,needAt 0 3,needAt 16 3,pool]
private def src := ByteArray.mk (Array.replicate 512 0)
private def agreement (v : View) (ws : Words := []) :=
  decide (roots v (fun i => field src ws v.format v.format.sectionTable (v.shBase i) .info) =
    roots old (countAt old src))
private def seen (v : View) := (roots v (countAt v src)).map (·.area.pos)

#guard seen old = [0,0,16] ∧ seen new = [0,0,16]
#guard agreement new
#guard !(agreement (vw #[needAt 0 3,needAt 16 3,needAt 0 3,pool]))
#guard !(agreement (vw #[needAt 0 2,needAt 16 2,pool]))
#guard !(agreement (vw #[needAt 0 3,needAt 0 4,needAt 16 3,pool]))
#guard !(agreement new [(⟨new.shBase 1 + 44,1⟩,⟨#[1]⟩)])

private def profile (v : View) (ws : Words := []) : Option (PLift (NoteSurvivors src ws old v 1)) := do
  if h : v.sections.size + 1 = old.sections.size then
    let rows (j : Fin v.sections.size) : Prop :=
      let i := if j.val < 1 then j.val else j.val + 1
      let a := old.sections[i]'(by have := j.isLt; change (if j.val < 1 then j.val else j.val + 1) < old.sections.size; split <;> omega)
      let b := v.sections[j]
      (b.kind = 0x6ffffffe ↔ a.kind = 0x6ffffffe) ∧
        (a.kind = 0x6ffffffe → b.file = a.file ∧
          v.sections[b.link]?.map (fun s => (s.kind,s.file)) = old.sections[a.link]?.map (fun s => (s.kind,s.file)) ∧
          field src ws v.format v.format.sectionTable (v.shBase j) .info = countAt old src i)
    letI (j : Fin v.sections.size) : Decidable (rows j) := by unfold rows; dsimp only; infer_instance
    if each : ∀ j, rows j then return ⟨⟨by decide,h,by decide,fun j hj => each ⟨j,hj⟩⟩⟩
    else none
  else none
#guard (profile new).isSome
#guard (profile (vw #[needAt 0 3,needAt 16 3,needAt 0 3,pool])).isNone
#guard (profile (vw #[needAt 0 2,needAt 16 2,pool])).isNone
#guard (profile (vw #[needAt 0 3,needAt 0 4,needAt 16 3,pool])).isNone
#guard (profile new [(⟨new.shBase 1 + 44,1⟩,⟨#[1]⟩)]).isNone
