import ProviderPolicy
import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView RetagPackage

private def providerContext (privateFile resident cacheFile : Bool) : Context String String where
  expand := fun text => if text == "$ORIGIN/../lib".toUTF8 then ["private"] else []
  env := []
  fallback := ["cache","system"]
  resident := fun name => if resident && name == "libpthread.so.0".toUTF8 then some "system" else none
  lookup := fun name dir => if name != "libpthread.so.0".toUTF8 then none else
    match dir with
    | "system" => some "system"
    | "cache" => if cacheFile then some "non-system-cache" else none
    | "private" => if privateFile then some "private" else none
    | _ => none

def check (src out : ByteArray) (suppress : Bool) : Except String String := do
  let some b ← pathNameSource src | throw "no original"
  let some s ← pathNameSource out | throw "no emitted roles"
  let mut seen := 0
  let mut uses := 0
  for (_,rs) in s.worlds do
    for r in rs do
      let refs ← refStrings r.pool r.rows
      need ((refs.filter (·.1 == 1))[0]? == some (1,"libpthread.so.0".toUTF8)) "wrong NEEDED ordinal"
      need (suppressDefault r == suppress) "wrong source bit"
      for (p,l,c,want) in [(false,false,false,if suppress then none else some "system"),
          (true,false,false,some "private"),(false,true,false,some "system"),(false,false,true,some "non-system-cache")] do
        let actual ← (providerContext p l c).providerFor ["cache"] r 0
        need (actual == some want) "provider mismatch"
      seen := seen+1
      uses := uses+r.uses.size
  need (seen==10 && uses==4000) "unexpected runtime roles"
  let common := MappedPathSet.policies b == MappedPathSet.policies s
  let verdict := (MappedPathSet.check src b "$ORIGIN/../lib".toUTF8 true out).map (fun _ => ())
  return s!"runtime-roles={seen} relocated-uses={uses} contexts-each=4 no-default={suppress} numeric-policies-equal={common} existing-check={repr verdict}"

def main (args : List String) : IO Unit := do
  let [base,other,mode] := args | throw (IO.userError "baseline comparison ordinary|NODEFLIB")
  IO.println (← IO.ofExcept (check (← IO.FS.readBinFile base) (← IO.FS.readBinFile other) (mode=="NODEFLIB")))
