import FirstChooser
open Patchelf Patchelf.Elf ClassView Patchelf.CLI
private def tagList (r : PathNameRole) := r.rows.toList.filterMap fun (t,_) => if t == 15 || t == 29 then some t else none
private def status (x : Except String ByteArray) : String := match x with
  | .ok _ => "ok"
  | .error e => e
def main (args : List String) : IO Unit := do
  let [input,request,dest] := args | throw (IO.userError "input request output")
  let src ← IO.FS.readBinFile input
  let text ← IO.FS.readBinFile request
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let (clean,_,frame) ← IO.ofExcept (ResolutionCache.prepareEdit src pe.elf)
  let some s ← IO.ofExcept (pathNameSource clean) | throw (IO.userError "missing path roles")
  IO.println s!"path tags after cache removal: {s.linked.map tagList}, {s.worlds.map (fun (p,rs) => (p,rs.map tagList))}"
  for force in [false,true] do
    let cfg : Options := { forceRpath := force }
    let cls := setClassPath clean text force none 4096 false
    let stored := StoredRunpath.setWithCapacity s.view clean text
    let fast := frame.bind (cacheFreePath? cfg clean text false)
    let expected ← IO.FS.readBinFile (dest ++ (if force then ".force" else ".plain"))
    IO.println s!"force={force} class={status cls} stored={status stored} fast={fast.isSome} expected={fast == some expected}"
