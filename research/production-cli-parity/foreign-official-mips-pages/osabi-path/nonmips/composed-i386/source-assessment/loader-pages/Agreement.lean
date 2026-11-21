import Patchelf.Elf.ClassPlacement
namespace Patchelf.Elf.ClassView.PageComparison
def historical (v : View) (source : ByteArray) (load page : Nat) (virtualArea : Span)
    (virt extra : Nat) : Except String Unit := do
  let prog := fun i => v.format.field source v.format.program (v.phBase i)
  let owner := prog load
  for i in [:v.segments.size] do
    let p := prog i
    if i != load && p .kind == 1 then
      let granule := max page (max (owner .alignment) (p .alignment))
      for g in [page,granule] do
        let lo := p .address / g * g
        let hi := Layout.roundUp (p .address+p .memorySize) g
        need (!virtualArea.overlaps ⟨lo,hi-lo⟩) "rounded LOAD collision"
  need (Layout.roundUp virt page == Layout.roundUp (virt+extra) page)
    "extension crosses a protection page"

theorem fallback (v : View) (src : ByteArray) (owner page : Nat) (window : Span) (virt extra : Nat) :
    checkTailPages v src owner page window virt extra none = historical v src owner page window virt extra := rfl
end Patchelf.Elf.ClassView.PageComparison
