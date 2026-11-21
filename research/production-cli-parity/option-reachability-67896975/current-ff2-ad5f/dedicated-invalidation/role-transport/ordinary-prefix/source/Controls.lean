import EndToEnd
open Patchelf Elf ClassView StoredNeeded CLI
#eval (do
 for file in ["cpp-cache","alias-0.so","alias-1.so","version-alias.so"] do
  let src ←IO.FS.readBinFile file
  for name in ["libfoo.so","libc.so.6"] do
   let names := [name.toUTF8]
   match CacheRemoval.verifiedPrimary src names with
   | .error e => IO.println (file,name,"source declined: "++e)
   | .ok q =>
    let actual ←IO.ofExcept (removeMipsOrPrimary src names false)
    let final := cacheRemovalPublication src q.val (fun _=>.error "") true
    IO.println (file,name,q.val.size,actual==q.val,final.isOk)
 for names in [[],["absent.so".toUTF8]] do
  let src ←IO.FS.readBinFile "cpp-cache"
  match CacheRemoval.verifiedPrimary src names with
  | .error e => IO.println ("bounded refusal",e,(removeMipsOrPrimary src names false).isOk)
  | .ok _ => throw (IO.userError "expected bounded refusal")
 : IO Unit)
