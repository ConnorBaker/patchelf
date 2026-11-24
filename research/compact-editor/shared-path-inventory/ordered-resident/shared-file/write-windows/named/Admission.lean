import Before
open Editor Header Dynamic FileReading Wheel
open private Image image from Editor.Dynamic
open private linkedName from SonameFile
namespace OrderedNames
set_option linter.unusedSimpArgs false
theorem after_includes {src ws fresh} (geometry : image (emit src ws) = .ok fresh)
    (name : ByteArray) {out} (accepted : archivedAfter src ws fresh geometry name = some out) :
    namedAfter src ws fresh geometry name = some out := by
  unfold archivedAfter at accepted
  unfold namedAfter
  cases old : LegacyNamed.project src ws with
  | none => simp [old] at accepted
  | some orig =>
    obtain ⟨q,accepted',values,layout⟩ := Fit.Named.previous orig
    have pool := congrArg (fun (v : Fit.Named.Data) => v.2.2.1) values
    have rows := congrArg (fun (v : Fit.Named.Data) => v.2.2.2) values
    change q.pool = orig.pool at pool
    change q.words = orig.words at rows
    cases xs : acquire ((nameLines 14 orig.pool orig.words).mapM id) with
    | none => simp only [old,bind,Option.bind_some,xs,Option.bind_none,reduceCtorEq] at accepted
    | some entry =>
      obtain ⟨xs',ns⟩ := entry
      have tmp : (nameLines 14 q.pool q.words).mapM id = .ok xs' := by rw [pool,rows,ns]
      simp only [old,bind,Option.bind_some,xs] at accepted
      by_cases last : xs'.getLast? = some name
      case neg => simp [verified,last,Option.bind_none] at accepted
      by_cases link : (linkedName fresh (format (src.extract 0 64))).toOption = some (some name)
      case neg => simp [verified,last,link,Option.bind_none] at accepted
      have freshLink : (linkedName fresh q.fmt).toOption = some (some name) := layout ▸ link
      have result : linkedName fresh q.fmt = .ok (some name) := okOfSome freshLink
      have vf : verified ((linkedName fresh q.fmt).toOption = some (some name)) = some ⟨freshLink⟩ := by simp [verified,freshLink]
      cases out
      simp only [accepted',bind,Option.bind_some,acquire,witness_ok tmp,Except.toOption, vf]
      simp [verified,last,Option.bind,result]

private theorem bindMono {x : Option α} {f g : α → Option β}
    (step : ∀ a b, f a = some b → g a = some b) {b} (h : x.bind f = some b) :
    x.bind g = some b := by
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨a,ha,step _ _ h⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1200000 in
theorem file_includes (src : ByteArray) (name : String) {out}
    (accepted : archivedFile src name = some out) : sonameFile src name = some out := by
  unfold archivedFile at accepted
  unfold sonameFile
  revert accepted
  simp only [bind]
  apply bindMono; intro _ _; apply bindMono; intro _ _
  apply bindMono; intro _ _; apply bindMono; intro _ _
  apply bindMono; rintro ⟨old,link⟩ _
  cases old with
  | none => exact id
  | some old =>
    apply bindMono; intro changed result
    unfold Wheel.withNames
    simp only [bind]
    repeat' (apply bindMono; intro x b)
    split
    next _ found =>
      try simp only [found]
      repeat' (apply bindMono; intro x b)
      intro accepted
      obtain ⟨claim,h,returned⟩ := Option.bind_eq_some_iff.mp accepted
      exact Option.bind_eq_some_iff.mpr ⟨claim,after_includes _ _ h,returned⟩
    next found => simp [found]
end OrderedNames
