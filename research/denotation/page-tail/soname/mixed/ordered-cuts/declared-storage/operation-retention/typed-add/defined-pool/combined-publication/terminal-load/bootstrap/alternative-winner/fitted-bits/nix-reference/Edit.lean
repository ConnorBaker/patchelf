import ReadSlot
import Bits
open Patchelf Elf ClassView CLI MappedPathSet

def readAt (b : ByteArray) (va width : Nat) : Except String ByteArray := do
  let v ← view b
  let (ls,_) ← InitialLoadTail.activation v b .glibcOpened
  v.runtimeBytes (some ls) b va width

def operand (b : ByteArray) (va : Nat) : Except String UInt8 := do
  let raw ← readAt b va 1
  let some byte := raw[0]? | throw "unreadable operand"
  return byte

def edit (b raw : ByteArray) (va : Nat) (mode : String) (mask : UInt8) : Except String (ByteArray × Nat) := do
  let some s ← pathNameSource b | throw "missing roles"
  let (role,area) :: _ ← pools b s | throw "missing pool"
  let [(_,off)] := (role.rows.filter fun row => pathTag row.1).toList | throw "missing unique path"
  let some old := (StringTable.mk role.pool).lookup off | throw "bad path spelling"
  let (ls,_) ← InitialLoadTail.activation s.view b .glibcOpened
  let site ← s.view.runtimeOrigin (some ls) b va 1
  let extra := if mode=="stop" then [site] else []
  let slot := (← withRead extra b area off old raw).val
  if mode=="stop" then return (← slot.convert 29,slot.stop)
  let i := site.pos-slot.span.pos
  need (slot.span.pos+raw.size < site.pos && i < old.size) "outside fitted padding"
  let some first := slot.bytes[i]? | throw "missing proposed byte"
  let patch := slot.bytes.set! i (FittedBits.choose (← operand b va) first mask)
  let mut tables := s.linked.toList.map fun r => (r,r.extent)
  for (_,rs) in s.worlds do
    for r in rs do tables := (r,← s.view.runtimeOrigin (some r.layers) b r.extent.pos r.extent.len)::tables
  let frames := slot.reads ++ (← prepare b s 29 false).reads ++ (← versionResources b s)
  return (← writeVersionMode b s area slot.span patch tables frames 29,slot.stop)

def main (args : List String) : IO UInt32 := do
  let [src,addr,mode,m,dest] := args | throw (IO.userError "source va mode mask destination")
  let va := addr.toNat!; let mask := m.toNat!.toUInt8
  let keep := FileConsumer.retain "opened program operand" (fun bytes => do return (← operand bytes va) &&& mask)
  let fixed := FileConsumer.retain "opened 31 following bytes" (fun bytes => readAt bytes (va+1) 31)
  let consumers := if mode.startsWith "fixed" then [keep,fixed] else [keep]
  if mode=="normal" || mode=="fixedNormal" then return ← runFlags ["--set-rpath","x","--output",dest,src] false (fun _ => consumers)
  let input ← IO.FS.readBinFile src
  let x := "x".toUTF8
  let a : FlagArgs := {values:=[("--set-rpath",.inr x),("--output",.inl dest)],files:=#[src]}
  let o : Options := {outputPath:=some dest,consumers:=consumers}
  let (out,stop) ← IO.ofExcept (edit input x va mode mask)
  let ready ← IO.ofExcept (pathOrNeededBytes a o input out)
  IO.println s!"stop={stop} source={← IO.ofExcept (operand input va)} target={← IO.ofExcept (operand ready.1 va)} valid={(validateBytes ready.1).isOk} exact={ready.1==out}"
  commitPrepared a o src input ready
  return 0
