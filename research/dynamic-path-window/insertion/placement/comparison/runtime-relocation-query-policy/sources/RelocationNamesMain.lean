import RelocationNames
open ElfDenotation Growth LocalRoles
private def name : RoleCore.Name → String
  | .noName => "NoName"
  | .named text => repr (text.val.map UInt8.toNat) |>.pretty

instance : ElfDenotation.RelocationNames.QueryPolicy := ElfDenotation.RelocationNames.aarch64Names
def main (args : List String) : IO Unit := do
  for path in args do
    let src := Buffer.ofByteArray (← IO.FS.readBinFile path)
    match RelocationNames.observe src with
    | .error err => IO.println s!"{path}: error {err}"
    | .ok (main,plt) =>
      IO.println s!"{path}: main={main.length} plt={plt.length}"
      for (ordinal,n) in plt.take 3 do
        IO.println s!"plt ordinal={ordinal} name={name n}"
