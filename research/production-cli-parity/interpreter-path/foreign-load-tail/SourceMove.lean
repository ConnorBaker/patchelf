import Patchelf.Elf.ClassPlacement
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView

/-- Original section and program declarations, their alignment and the selected
    access footprint suffice for the exact move used by standalone and compound edits. -/
theorem interpreterMove_source (v : View) (src path : ByteArray) (s : Section)
    (pi si cursor cut virt : Nat)
    (p : uniqueIndex v.segments (·.kind == 3) "interpreter program" = .ok pi)
    (q : uniqueIndex v.sections (· == s) "interpreter section" = .ok si) :
    let f := v.format
    let ip := f.field src f.program (v.phBase pi)
    let a := max 1 (f.field src f.sectionTable (v.shBase si) .alignment)
    let pos := Layout.roundUp cursor a
    let addr := virt+pos-cut
    (ip .offset == s.file.pos && ip .address == s.addr && ip .fileSize == s.file.len &&
      ip .memorySize == s.file.len && (ip .physicalAddress == 0 || ip .physicalAddress == ip .address)) = true →
    (addr%a == 0 && (ip .alignment ≤ 1 || addr%ip .alignment == pos%ip .alignment)) = true →
    v.exclusive s.file (some s) v.segments[pi]? = true →
    interpreterMove v src s path cursor cut virt =
      .ok (pi,⟨si,s,⟨pos,(path.push 0).size⟩,addr,path.push 0⟩) := by
  dsimp only
  intro owner align exclusive
  simp [interpreterMove, p, q, Bind.bind, Except.bind, ClassView.need, owner, align, exclusive,
    Pure.pure, Except.pure]
#print axioms interpreterMove_source
