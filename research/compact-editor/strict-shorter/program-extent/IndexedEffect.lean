import ElfTheory.FirstPath

open ElfTheory Editor Editor.Header

/-- Check the existing public file relation on a separately supplied outcome. -/
def certify (src out name : ByteArray) : Option (PLift (Addition.PathReads src out name false)) := do
  let o ← Removal.original? src
  let f ← Removal.original? out
  let s := Addition.pathSelection false
  let ⟨before,old⟩ ← (s.read o).attach
  let ws : Writes := (List.range src.size).filterMap fun i =>
    if out[i]? == src[i]? then none else out[i]?.map (fun b => (i,ByteArray.empty.push b))
  let ⟨spans,seen⟩ ← (Addition.enrolled? o f.rows ws true true true).attach
  if h : Removal.roleNames s.tag f.tables f.rows = some (before.map (fun ns => ns.dropLast ++ [name])) ∧
      s.pathFrame o f.tables f.rows ∧ f.lines = o.lines ∧ f.root.named.file = o.root.named.file ∧
      f.root.runtime.va = o.root.runtime.va ∧ LoadMapping.agrees o.root.programs f.root.programs ∧
      out.size = src.size ∧ out = emit src ws ∧ (ResolutionNote.state src).1 = some ⟨none,[]⟩ ∧
      ∀ a ∈ spans, a.bytes out = a.bytes src then
    return ⟨by
      obtain ⟨names,frame,deps,dyn,va,loads,size,wire,free,held⟩ := h
      -- The historical PathReads obtained original cache absence inside enrollment.
      try refine ⟨?_,free⟩
      exact ⟨o,f,before,ws,true,spans,old,names,frame,deps,dyn,va,loads,size,wire,seen,held⟩⟩
  else none

def main (args : List String) : IO Unit := do
  let [a,b,n] := args | throw (IO.userError "expected original, output and requested RUNPATH")
  unless (certify (← IO.FS.readBinFile a) (← IO.FS.readBinFile b) n.toUTF8).isSome do
    throw (IO.userError "file does not satisfy the selected path relation for these writes")
