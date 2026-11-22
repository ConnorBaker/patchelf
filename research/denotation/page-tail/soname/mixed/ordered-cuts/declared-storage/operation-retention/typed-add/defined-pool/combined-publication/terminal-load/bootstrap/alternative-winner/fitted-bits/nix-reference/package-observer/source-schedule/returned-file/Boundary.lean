import Applied
open Patchelf Elf ClassView StoredNeeded SourceWindow CLI
#eval show IO Unit from do
  if let some path ← IO.getEnv "PATCH_RETURNED_SOURCE" then
    let src ← IO.FS.readBinFile path
    let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
    let text := "$ORIGIN/new".toUTF8
    let ⟨(out,ws),_⟩ ← IO.ofExcept (planned src text key 482 191)
    let ds ← IO.ofExcept (InitialLoadTail.fromImage src)
    let v ← IO.ofExcept (view src)
    let (ls,_) ← IO.ofExcept (InitialLoadTail.activation v src .glibcOpened)
    let some (_,[(area,_)]) := ds.head? | throw (IO.userError "expected one retained initializer")
    let site ← IO.ofExcept (v.runtimeOrigin (some ls) src area.pos 1)
    for b in [src[site.pos]!,src[site.pos]! ^^^ 1] do
      let writes := ((⟨site.pos,1⟩,⟨#[b]⟩)::ws)
      let other := emit src writes
      let projected := (tails src writes).map (fun _ => true)
      let ordinary := (pathOrNeededBytes (args text "dest" "src") {} src other).map fun p => (p.1==other,p.1==out)
      IO.println s!"off={site.pos} byte={b} source={repr projected} ordinary={repr ordinary}"
