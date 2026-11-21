import PublicFile
open Patchelf Elf ClassView Patchelf.Research.Growth
def extraTag (k : Nat) := pathStringTag k && !stringRefTag k
example : [0x6ffffefa,0x6ffffefb,0x6ffffefc,0x7ffffffd,0x7fffffff].all
    (fun k => extraTag k && !knownPathConsumer (DynTag.decodeU64 k.toUInt64)) = true := by decide
def status (x : Except String α) := match x with | .ok _ => "ok" | .error e => e
def more (pool : ByteArray) (rs : Array (Nat × Nat)) : Except String (Array (Nat × Option (Option String))) := do
  let xs ← pathRoleStrings pool rs
  return (xs.filter (fun r => extraTag r.1)).map fun r => (r.1,r.2.map String.fromUTF8?)
def main (args : List String) : IO Unit := do
  let [file,request] := args | throw (IO.userError "input request")
  let src ← IO.FS.readBinFile file
  let raw := request.toUTF8
  let v ← IO.ofExcept (view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let rs ← IO.ofExcept (v.format.rows src dyn.file)
  let linked ← IO.ofExcept (more (pool.file.bytes src) rs)
  let worlds ← IO.ofExcept (v.worldValues src .both fun _ ls origins => origins.mapM fun root => do
    let (_,rows) ← v.mappedDynamic src ls root
    let (_,bytes) ← v.mappedPool src ls rows
    more bytes rows)
  unless worlds.length==5 && worlds.all (fun (_,roles) => roles.length==2 && roles.all (· == linked)) do throw (IO.userError "role disagreement")
  let .ok xs := v.dynamicStrings src | throw (IO.userError "original refs")
  IO.println ("declared + 10 mapped", reprStr linked, "four-tag count", xs.size)
  IO.println ("scrub",status (mipsPathSource v src false),"qualified",status (verifiedFile src raw 4096),
    "forced",status (setClassPath src raw true none 4096 false),"ordinary",status (setClassPath src raw false none 4096 false))
