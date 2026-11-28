import ElfTheory.Addition
import ElfTheory.CacheBuild
open ElfTheory Editor Header Addition

/-- An explicit scheduled write with original capacity and disjoint later writes. -/
def visits (src : ByteArray) (ws : Writes) (pos : Nat) (value : ByteArray) : Bool :=
  ws.zipIdx.any fun (w,k) => w == (pos,value) &&
    CacheBuild.room (emit src (ws.take k)) value pos (ws.drop (k+1)) []

def main (args : List String) : IO Unit := do
 let [input,request,policy] := args | throw (IO.userError "original, requested pathname, expected fill byte")
 let name := request.toUTF8
 let src ← IO.FS.readBinFile input
 let some o := Removal.original? src | throw (IO.userError "no original")
 let some l := VersionOwners.Runtime.route src | throw (IO.userError "no source layout")
 let some idx := (NeededRead.values (Selection.runpath.rows o.rows) 29).getLast? | throw (IO.userError "no path")
 let some old := Indirect.spelling (l.pool.bytes src) idx | throw (IO.userError "no source spelling")
 let pos := l.pool.pos+idx
 let a : Area := ⟨pos,old.size⟩
 let some held := Removal.subscribers? src o.root o.rows [a] | throw (IO.userError "no source subscriptions")
 let notes ← IO.ofExcept ((Editor.ResolutionNote.carrierAreas src.size).run.run src)
 let fill := UInt8.ofNat ((policy.toNat?.getD 0).min 255)
 let body := PathFitting.prescribed src src (if policy == "held" then held ++ notes else []) [] a fill
 let slot := PathFitting.acquire? src o 29 name
 let fit := slot.all fun s => visits src s.writes pos body
 let mut somePaid := false
 let mut windows := true
 for how in [Binding.inPlace,.relocated,.fitting] do
   let some i := input? src [name] how .runpath | continue
   let license := do
     let ss ← i.protection?
     guard (ss.all (·.stop ≤ src.size) && preserves src ss i.writes)
     return Removal.licensed i.bound i.raw (← i.bound.support? i.after i.raw false)
   let window := visits src i.writes pos body
   IO.println s!"input moved={how == .relocated} capacity={license == some true} prescribed={window}"
   somePaid := somePaid || license == some true
   windows := windows && window
 unless fit && somePaid && windows && changesPath? src name false == some true do
   throw (IO.userError "original does not supply this window for every alternative")
 IO.println s!"old word {idx}, original position {pos}, eligible original window {body.size} bytes"
