import ElfTheory.FirstPathPublication
import Editor.SearchPath.FirstProvider
open ElfTheory

private def prior (src : ByteArray) : Option ByteArray := do
  let o ← Removal.original? src
  let tag := if (NeededRead.values o.rows 29).isEmpty then 15 else 29
  let paths ← Removal.roleNames tag o.tables o.rows
  let names := paths.map (fun xs => xs.getLast?.getD .empty)
  let name ← names.head?
  guard (names.all (· == name))
  return name

theorem unchangedAddElection (src : ByteArray) : Addition.agreedPath? src = prior src := by
  simp only [Addition.agreedPath?,prior,PathOperation.effective?,PathOperation.common?,bind_assoc,pure_bind]

/-- A stable unrestricted search preserves the first eligible directory for each
    direct import when the original ELF has a representable path assignment. -/
theorem retainedFirst (o : Removal.Original src) (probe : ByteArray → Bool)
    (initial : PathOperation.input? src = some (some (oldTag,old,needs,true)))
    (single : (Addition.pathSelection force).read o = some [[old],[old],[old]])
    (imports : o.lines = [needs,needs,needs])
    (changed : Addition.changesPath? src (Editor.SearchPath.shrink (m := Id) probe old needs []) force = some true)
    (space : Addition.Source src [Editor.SearchPath.shrink (m := Id) probe old needs []] (Addition.pathSelection force))
    (held : RelocationTargets.protect? src o.root.f o.root.machine o.root.programs o.rows o.root.runtime = some areas) :
    ∃ out, FirstPath.set? src (Editor.SearchPath.shrink (m := Id) probe old needs []) force = some out ∧
      ∀ need ∈ needs, ∀ hit : ByteArray → Bool,
        (∀ d ∈ FirstProvider.directories old, d[0]? = some 47 → hit d = probe (d.push 47 ++ need)) →
        let first := fun b => (PathOperation.input? b).join.bind fun p => (FirstProvider.directories p.2.1).find? hit
        first out = first src := by
  obtain ⟨out,built,published,_⟩ := FirstPath.set_from_search o (fun p ns => Editor.SearchPath.shrink (m := Id) probe p ns [])
    single imports changed space held
  refine ⟨out,built,?_⟩
  intro need member hit stable
  simp only [initial,published,Option.join_some,Option.bind_some]
  exact FirstProvider.first_shrink old needs probe need member hit stable
