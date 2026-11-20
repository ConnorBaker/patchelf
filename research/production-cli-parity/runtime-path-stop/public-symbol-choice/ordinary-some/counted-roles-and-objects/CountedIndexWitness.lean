import Patchelf.Elf.MappedPathSet
open Patchelf.Elf Patchelf.Elf.ClassView
open Patchelf.Elf.ClassView.MappedPathSet

private instance (sites : Array PathIndex) (text : ByteArray) (site : PathIndex) (i : Nat) :
    Decidable (PathIndex.Candidate sites text site i) := by
  unfold PathIndex.Candidate
  infer_instance

/-- Only original sites, candidate codes, planned words and frame bytes. -/
def sourceReady (src visible : ByteArray) (p : Plan) : Prop :=
  (p.sites.toList.all fun s => decide (PathIndex.Candidate p.sites visible s 38)) = true ∧
  StoredNeeded.Licensed src
    (PathIndex.words p.format (p.sites.toList.map (fun s => (s,38))) ++ p.fixed) p.reads

instance (src visible : ByteArray) (p : Plan) : Decidable (sourceReady src visible p) := by
  unfold sourceReady; infer_instance

theorem ready_resources (ready : sourceReady src visible p) :
    PathIndex.Resources p.format src visible p.sites (fun _ => true)
      (p.sites.toList.map fun s => (s,38)) p.fixed p.reads := by
  refine ⟨⟨by simp [Function.comp_def],?_⟩,ready.2⟩
  intro s i member
  obtain ⟨x,hx,e⟩ := List.mem_map.mp member
  cases e
  exact ⟨of_decide_eq_true ((List.all_eq_true.mp ready.1) _ hx),by simp⟩

def main (args : List String) : IO Unit := do
  let [input,operand] := args | throw (IO.userError "INPUT OPERAND")
  let src ← IO.FS.readBinFile input
  let raw ← IO.FS.readBinFile operand
  let some source ← IO.ofExcept (pathNameSource src) | throw (IO.userError "no roles")
  let visible := raw.extract 0 (raw.data.findIdx (· == 0))
  let p ← IO.ofExcept (prepare src source 29 true (counted := some raw))
  if ready : sourceReady src visible p then
    let some first := p.sites[0]? | throw (IO.userError "no site")
    have resources := ready_resources ready
    have _actual := assignPathIndices_useful (linked := first.field)
      (initial := first.old) resources
    IO.println "source_resources=true; actual assignPathIndices useful theorem consumed"
  else throw (IO.userError "source resources false")
