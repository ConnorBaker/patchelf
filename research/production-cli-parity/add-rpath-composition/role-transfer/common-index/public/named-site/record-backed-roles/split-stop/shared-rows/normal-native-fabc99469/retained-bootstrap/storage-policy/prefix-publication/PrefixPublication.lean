import TypedFile
import PrefixValidity
import PrefixRelocations
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot
namespace PrefixAdd
abbrev Root := Nat × Nat × Span
abbrev Same (src out : ByteArray) (r : Root) := ∃ value,
  EarlierRoot.observe src r.1 r.2.1 r.2.2=.ok value ∧ EarlierRoot.observe out r.1 r.2.1 r.2.2=.ok value
private def retainRoots (q : Offer src text) : (rs : List Root) →
    Except String (PLift (∀ r∈rs, Same src (emit src q.ws) r))
  | [] => pure ⟨by simp⟩
  | r :: rs => do
    let ⟨one⟩ ← q.retain r.1 r.2.1 r.2.2
    let ⟨tail⟩ ← retainRoots q rs
    return ⟨by intro s h; rcases List.mem_cons.mp h with rfl|member; exact one; exact tail s member⟩

structure Publication (src arg : ByteArray) (dest path : String) (rs : List Root) extends Original src arg dest path where
  component : ∃ a b, Run.dynStrings parsed.elf .runpath=.ok a ∧ Run.dynStrings parsed.elf .rpath=.ok b ∧
    text=appendPathComponent ((a.getLast? <|> b.getLast?).getD {}) arg
  model : Model q
  named : Named toOriginal model
  wire : validateBytes (emit src q.ws)=.ok ()
  reloc : retainRuntimeRelocations src (emit src q.ws)=.ok ()
  roots : ∀ r∈rs, Same src (emit src q.ws) r
  action : ∀ w w', IO.FS.readBinFile ⟨path⟩ w=.ok src w' →
    flagFile (args arg dest path) {outputPath:=some dest} ⟨path⟩ [] w =
      commitPrepared (args arg dest path) {outputPath:=some dest} ⟨path⟩ src (emit src q.ws,none) w'

def publication (src arg : ByteArray) (dest path : String) (roots : List Root) : Except String (Publication src arg dest path roots) := do
  let o ← original src arg dest path
  let ⟨a,h⟩ ← marked (Run.dynStrings o.parsed.elf .runpath)
  let ⟨b,k⟩ ← marked (Run.dynStrings o.parsed.elf .rpath)
  let ⟨operand⟩ ← needProof (o.text=appendPathComponent ((a.getLast? <|> b.getLast?).getD {}) arg) "original operand"
  let m ← typed o.q
  let ⟨n⟩ ← namedFile o m
  let ⟨wire⟩ ← m.geometry o.parsed
  let ⟨rel⟩ ← relocations o.q
  let ⟨rs⟩ ← retainRoots o.q roots
  return ⟨o,⟨a,b,h,k,operand⟩,m,n,wire n.isValid,rel,rs,n.commit (wire n.isValid) rel⟩
end PrefixAdd
