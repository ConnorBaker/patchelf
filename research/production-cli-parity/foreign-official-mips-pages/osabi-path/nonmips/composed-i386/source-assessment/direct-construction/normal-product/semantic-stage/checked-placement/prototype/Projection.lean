module
public import DataCut
public import Patchelf.Elf.SourceInsertion.ConstructedPath
@[expose] public section
namespace PoolAppend.DataCut
theorem reached {p : Direct.Plan src text tag page} (h : Direct.prepare src text tag page = .ok p) :
    run src text tag page = .ok p.out := by
  unfold Direct.prepare at h
  unfold run
  generalize hO : original src text = a at *
  cases a with
  | error => contradiction
  | ok o =>
    simp only [bind, Except.bind] at *
    generalize hQ : o.prepare tag page = b at *
    cases b with
    | error => contradiction
    | ok q =>
      repeat first | contradiction | split at h
      cases h
      rfl
