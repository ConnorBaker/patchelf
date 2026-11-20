import ActualClass
import PlainInputs
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases ResolutionCache.Projection
open OrdinaryFitting.SourceClass.Names
private def why (r : Except String α) : String :=
  match r with | .error s => s | .ok _ => "ok"
def pairs (src text : ByteArray) : Except String (List String) := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let body := (FileTrailer.split src pe.elf).body
  let some a := sourceReady body pe.elf | throw "source cache owner"
  let clean := emit body a.x.val
  let v ← view clean
  let pool ← v.section clean ".dynstr"
  let dyn ← v.section clean ".dynamic"
  let rows ← v.format.rows clean dyn.file
  let some needed := rows.find? (fun r => r.1==1) | throw "missing dependency"
  let some path := rows.find? (fun r => r.1==29) | throw "missing counted RUNPATH"
  let some name := (StringTable.mk (pool.file.bytes clean)).lookup needed.2 | throw "missing original dependency"
  let some ⟨mid,_⟩ := typedReadSource body a.x.val a.valid a.enough pe.elf pe.isValid a.n | throw "typed source"
  let some p := PlainForce.acquire clean text mid.elf | throw "old empty-slot acquisition"
  let endName : Span := ⟨pool.file.pos+needed.2+name.size,1⟩
  let endPath : Span := ⟨pool.file.pos+path.2+text.size,1⟩
  let plain ← match h : StringTable.findNullFrom text 0 0 with | none => pure (PLift.up h) | _ => throw "counted NUL"
  let query := fun (row : Row) (pos : Nat) (ws : Words) =>
    why (single clean text ws pool.file pos 29 row plain.down)
  let pos := pool.file.pos+path.2
  return [query needed pos (p.writes false),query path pos (p.writes false),
    query needed pos ((endName,⟨#[0]⟩)::p.writes false),
    query needed pos ((endName,⟨#[88]⟩)::p.writes false),
    query path pos ((endPath,⟨#[88]⟩)::p.writes false),query path (pos+1) (p.writes false)]
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "cached source needed")
  let result ← IO.ofExcept (pairs (← IO.FS.readBinFile file) ".".toUTF8)
  IO.println (repr result)
  unless result==["ok","ok","ok","incompatible original CString bytes","missing assigned path bytes","independent path cell"] do
    throw (IO.userError "unexpected class CString control")
