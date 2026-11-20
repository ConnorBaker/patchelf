import NominalSource
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.ClassView
open Patchelf.Elf.NeededReplacement Patchelf.Elf.ClassView.NeededRoleRows
namespace VersionWord.Joint

private theorem run_of_contents {q : Q α} (h : contents q bs = .ok a) :
    ∃ trace, q.run bs = .ok (a,trace) := by
  cases r : q.run bs with
  | error e =>
    change Except.map Prod.fst _ = .ok a at h
    rw [r] at h; cases h
  | ok data =>
    cases data with | mk b tr =>
      change Except.map Prod.fst _ = .ok a at h
      rw [r] at h
      cases h
      exact ⟨tr,rfl⟩

def decodeSites (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (f : Format) :
    (sites : List Site) → Except String {xs // sites.mapM (fun s => decode f s (s.word.bytes (emit src ws))) = .ok xs}
  | [] => pure ⟨[],rfl⟩
  | s::ss => do
    let ⟨fit⟩ ← needProof (s.word.pos+s.word.len ≤ src.size) "nominal dependency index is out of bounds"
    let ⟨name,e⟩ ← record (decode f s (poolCells src ws s.word))
    let ⟨rest,rs⟩ ← decodeSites src ws valid f ss
    return ⟨name::rest,by simp [List.mapM_cons,poolCells_emitted valid fit,e,rs,pure,Except.pure,Bind.bind,Except.bind]⟩

def nominalEffect (src : ByteArray) (ws : Words) (pairs : List Names) (valid : Licensed src ws []) :
    Except String (PLift (Effect src (emit src ws) pairs)) := do
  let ⟨(old,vs),orig⟩ ← record (interpret src)
  let ⟨(f,sites),shape⟩ ← nominalSites src ws valid
  let ⟨names,refs⟩ ← decodeSites src ws valid f sites
  let ⟨wanted⟩ ← needProof (vs = [] ∧ names = old.map (action pairs)) "different nominal dependency meaning"
  have empty : contents (requirements (emit src ws).size) (emit src ws) = .ok ((f,sites),[]) := by
    rw [requirements,contents_bind,shape]; rfl
  return ⟨old,vs,orig,by
    obtain ⟨r,req⟩ := run_of_contents empty
    simp only [interpret,req,refs,wanted.1,wanted.2,Bind.bind,Except.bind,pure,Except.pure]⟩
end VersionWord.Joint
#print axioms VersionWord.Joint.nominalEffect
