import TypedValidity
open Patchelf Elf CLI EarlierRoot StoredNeeded
namespace PrefixAdd

structure Named (o : Original src arg dest path) (m : Model o.q) : Prop where
  isValid : m.elf.IsValid
  reads : Names o m

def namedFile (o : Original src arg dest path) (m : Model o.q) : Except String (PLift (Named o m)) := do
  let ⟨v⟩ ← valid o m
  let ⟨n⟩ ← names o m
  return ⟨⟨v,n⟩⟩

theorem Named.commit {src arg : ByteArray} {dest path : String} {o : Original src arg dest path}
    {m : Model o.q} (n : Named o m) (wire : validateBytes (emit src o.q.ws)=.ok ())
    (rel : ClassView.retainRuntimeRelocations src (emit src o.q.ws)=.ok ())
    (w w' : Void IO.RealWorld) (input : IO.FS.readBinFile ⟨path⟩ w=.ok src w') :
    flagFile (args arg dest path) {outputPath:=some dest} ⟨path⟩ [] w =
      commitPrepared (args arg dest path) {outputPath:=some dest} ⟨path⟩ src (emit src o.q.ws,none) w' :=
  o.run ⟨m.elf,n.isValid⟩ wire (parsed m n.isValid) n.reads.rp n.reads.run n.reads.deps rel w w' input
end PrefixAdd
