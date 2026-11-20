import LiveReads
open Patchelf.Elf ClassView StoredNeeded MappedPathSet
namespace CleanupProof.Live
def linked (s : PathNameSource) (init : List Span) : Except String (List Span) := do
  let mut reads := init
  for role in s.linked do reads := role.extent::reads
  return reads

def runtime (s : PathNameSource) (current : ByteArray) (init : List Span) : Except String (List Span) := do
  let mut reads := init
  for (_,roles) in s.worlds do
    for role in roles do
      for i in [:role.rows.size+1] do
        reads := (← s.view.runtimeOrigin (some role.layers) current
          (role.extent.pos+i*s.view.format.dynamic.size) s.view.format.dynamic.size)::reads
  return reads

theorem linked_keeps (run : linked s init = .ok out) : ∀ x ∈ init, x ∈ out := by
  simp only [linked,pure_bind,bind_pure,← Array.forIn_toList] at run
  apply loop_keeps _ _ _ _ _ run
  rintro role ys z h x hx
  cases h
  exact List.mem_cons_of_mem _ hx

private theorem yields {e : Except String (List Span)} {z : ForInStep (List Span)}
    (h : (e >>= fun r => pure (ForInStep.yield r)) = .ok z) :
    ∃ r, e = .ok r ∧ z = .yield r := by cases e <;> cases h; exact ⟨_,rfl,rfl⟩

theorem runtime_keeps (run : runtime s current init = .ok out) : ∀ x ∈ init, x ∈ out := by
  simp only [runtime,pure_bind,bind_pure] at run
  apply loop_keeps _ _ _ _ _ run
  rintro ⟨page,roles⟩ ys z h
  dsimp only at h
  obtain ⟨r,hr,rfl⟩ := yields (e := forIn roles ys _) h
  apply loop_keeps _ _ _ _ _ hr
  intro role ys z h
  obtain ⟨r,hr,rfl⟩ := yields (e := forIn [:role.rows.size+1] ys _) h
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
  apply loop_keeps _ _ _ _ _ hr
  intro i ys z h x hx
  cases q : s.view.runtimeOrigin (some role.layers) current (role.extent.pos+i*s.view.format.dynamic.size) s.view.format.dynamic.size with
  | error e => simp [q,bind,Except.bind] at h
  | ok area => cases (show Except.ok (ε:=String) (ForInStep.yield (area::ys)) = .ok z by simpa [q,bind,Except.bind,pure,Except.pure] using h); exact List.mem_cons_of_mem _ hx
end CleanupProof.Live
