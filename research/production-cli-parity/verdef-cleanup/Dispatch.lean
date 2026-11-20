import RangeReads
namespace Patchelf.Research.VerdefPath
open Elf ClassView

private instance : ReflBEq ByteArray where
  rfl := by intro b; cases b with | mk arr => change (arr == arr) = true; simp

theorem checked_reads (a : Input) (src text : ByteArray)
    (parsed : view (a.output src text) = .ok a.v)
    (named : a.v.dynamicStrings (a.output src text) = .ok (a.refs.map (editedRef (a.oldTag src) text)))
    (runtime : runtimeStrings a.v (a.output src text) = .ok (a.refs.map (editedRef (a.oldTag src) text)))
    (ver : a.v.versionDefinitions (a.output src text) = .ok a.defs) :
    checked a src text = .ok (a.output src text) := by
  unfold checked
  dsimp only []
  rw [parsed]
  dsimp only [bind,Except.bind]
  rw [named]
  dsimp only [bind,Except.bind]
  rw [runtime]
  have same : a.refs.map (editedRef (a.oldTag src) text) =
      a.refs.map (fun (key,val) => (key,if key == a.oldTag src then text else val)) := by
    congr 1
  simp only [same,beq_self_eq_true,Bool.and_self]
  have yes : need true "replacement readback differs" = .ok () := rfl
  rw [yes]
  dsimp only []
  rw [ver]
  simp [VersionDefinitions.retained,need]
  rfl

theorem path_dispatch (a : Input) (src text : ByteArray) (page : Nat) (force : Bool)
    (g : Gates a src text force) (present : a.refs.any (fun (key,_) => key == 15 || key == 29) = true) :
    setClassPath src text force none page false = replaceSlot src text force := by
  unfold setClassPath
  rw [g.source]
  change (do let refs ← a.v.dynamicStrings src; if refs.any _ then _ else _) = _
  rw [g.refs]
  change (if a.refs.any _ then _ else _) = _
  rw [present]
  rfl

end Patchelf.Research.VerdefPath
