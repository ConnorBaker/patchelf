import RawMode
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded OriginalComparison.ForceCLI NixReference

private def key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8

private def check (test : Bool) (what : String) : IO Unit :=
  unless test do throw (IO.userError what)

private def boundary : IO Unit := do
  let zero := ByteArray.mk (Array.replicate 48 0)
  let ws : Words := [(⟨8,13⟩,key.extract 0 13), (⟨21,19⟩,key.extract 13 32)]
  let out := emit zero ws
  check ((ws.all fun w => !query w.2 key) && !query zero key && query out key &&
    resources zero ws [⟨key,false,true⟩] && !resources zero ws [⟨key,false,false⟩]) "joint boundary"
  let shared : Words := [(⟨8,20⟩,key.extract 0 20),(⟨21,19⟩,key.extract 13 32)]
  check (resources zero shared [⟨key,false,true⟩] && emit zero shared == out) "equal overlap"
  let remove : Words := [(⟨8,1⟩,⟨#[0]⟩), (⟨39,1⟩,⟨#[0]⟩)]
  check (resources out remove [⟨key,true,false⟩] && !query (emit out remove) key) "boundary removal"
  IO.println "boundary: separate 13/19-byte assignments create a new match; two 1-byte assignments destroy it"

def main (args : List String) : IO Unit := do
  boundary
  let [file,dest,expected] := args | throw (IO.userError "SOURCE DEST absent|live")
  let src ← IO.FS.readBinFile file
  let keep := expected == "live"
  let selected := [⟨key,true,keep⟩,⟨"00000000000000000000000000000000".toUTF8,false,false⟩]
  match observedCommand src "$ORIGIN/providers" dest file selected with
  | .error reason => throw (IO.userError reason)
  | .ok ⟨f,_⟩ =>
    let out := emit src f.plan.words
    check (query out key == keep && !resources src f.plan.words [⟨key,true,!keep⟩] &&
      !resources src f.plan.words [⟨key,false,keep⟩]) "wrong expected membership"
    IO.FS.writeBinFile dest out
    IO.println (repr (f.plan.words.map (fun (s,_) => (s.pos,s.len)),starts src key,starts out key))
