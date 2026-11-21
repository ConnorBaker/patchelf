import RoleEnroll
open Patchelf Elf ClassView StoredNeeded
namespace ModeVirtual
private def mark (a : Except String α) : Except String {x // a=.ok x} :=
  match a with
  | .ok x => .ok ⟨x,rfl⟩
  | .error e => .error e
abbrev World := Nat × List LoadPages × List Nat
structure Capture (s : ModeWitness.Source src text tag) where
  headerSource : HeaderSource src s.ws
  worlds : List World
  original : phtWorlds s.v (fun i => s.v.format.field src s.v.format.program (s.v.phBase i)) .both=.ok worlds
  freshView : view (emit src s.ws)=.ok s.v
  freshWorlds : phtWorlds s.v (fun i => s.v.format.field (emit src s.ws) s.v.format.program (s.v.phBase i)) .both=.ok worlds
  each : ∀ w : Fin worlds.length, ∀ o : Fin worlds[w].2.2.length,
    Role s.toScene worlds[w].2.1 worlds[w].2.2[o]

def capture (s : ModeWitness.Source src text tag) : Except String (Capture s) := do
  let h ← header src s.ws
  let ⟨worlds,original⟩ ← mark (phtWorlds s.v (fun i => s.v.format.field src s.v.format.program (s.v.phBase i)) .both)
  let one := fun (w : Fin worlds.length) (o : Fin worlds[w].2.2.length) =>
    (role s.toScene worlds[w].2.1 worlds[w].2.2[o]).toOption
  if good : ∀ (w : Fin worlds.length) (o : Fin worlds[w].2.2.length), (one w o).isSome then
    return ⟨h,worlds,original,(view_same h).trans s.seen,
      (worlds_same src s.ws s.v (h.programs s.seen) .both).trans original,
      fun w o => (one w o).get (good w o)⟩
  throw "original virtual role lacks source support"
end ModeVirtual

namespace ModeVirtualControl
private def trial (src : ByteArray) (tag : Nat) : Except String (List (Nat×Nat)) := do
  let source ← ModeWitness.acquire src "/nonexistent".toUTF8 tag
  let c ← ModeVirtual.capture source
  return c.worlds.map fun (page,_,origins) => (page,origins.length)
def run (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    for tag in [15,29] do
      IO.println s!"{System.FilePath.fileName path} mode={tag} {repr (trial src tag)}"
end ModeVirtualControl
#print axioms ModeVirtual.capture
