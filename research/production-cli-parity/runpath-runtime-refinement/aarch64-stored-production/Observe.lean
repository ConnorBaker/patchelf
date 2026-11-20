import PackagingAppendUseful
open ElfDenotation Growth LocalRoles RoleCore RelocationNames
namespace Audit
local instance : QueryPolicy := aarch64Names
def compare [BEq α] (label : String) (read : Buffer → Except String α) (s e : Buffer) := do
  match read s,read e with
  | .ok a,.ok b => IO.println s!"{label}={a==b}"
  | .error why,_ => IO.println s!"{label} original error {why}"
  | _,.error why => IO.println s!"{label} edited error {why}"
def check (s e : Buffer) (text : String) : IO Unit := do
  compare "relocation names" RelocationNames.observe s e
  compare "eager version indices" EagerVersym.observe s e
  compare "package versions" PackageVersions.observe s e
  compare "runtime bytes" RoleGeometry.contents s e
  let left := RuntimeSymbolSelection.observeNames s
  let right := RuntimeSymbolSelection.observeNames e
  match left, right with
  | .ok l,.ok r => IO.println s!"names={l==r} count={l.length}/{r.length}"
  | .error err,_ => IO.println s!"source name error {err}"
  | _,.error err => IO.println s!"edited name error {err}"
  match RunpathChoice.observe s, RunpathChoice.observe e with
  | .ok (a,p),.ok (b,q) => IO.println s!"paths={b.map (fun x => (x.1,x.2.val)) == [(29,text.toUTF8.data.toList)]} absent={b.isEmpty} sourcePathCount={a.length} otherEntries={p==q}"
  | .error err,_ => IO.println s!"source path error {err}"
  | _,.error err => IO.println s!"edited path error {err}"
end Audit
def main (args : List String) : IO Unit := do
  for batch in args.toChunks 3 do
    let [source,edited,text] := batch | throw (IO.userError "source edited text")
    IO.println edited
    Audit.check (Buffer.ofByteArray (← IO.FS.readBinFile source)) (Buffer.ofByteArray (← IO.FS.readBinFile edited)) text
