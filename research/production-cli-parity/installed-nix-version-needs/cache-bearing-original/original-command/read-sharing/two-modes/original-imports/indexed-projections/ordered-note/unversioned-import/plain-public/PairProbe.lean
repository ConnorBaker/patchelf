import CacheModeQualified
open Patchelf.Elf.ResolutionCache.Projection CacheFitImage OriginalComparison.ForceCLI
open Patchelf Patchelf.Elf ClassView StoredNeeded Patchelf.CLI ResolutionCache.Phases CacheFitImage.TwoMode
private def stat (e : Except String α) := match e with | .ok _ => "ok" | .error s => s
def diagnostic (src text : ByteArray) (force : Bool) : Except String String := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let body := (FileTrailer.split src pe.elf).body
  let a ← actionSource force (actualPhase force) body text pe "edited" #["fixture"]
  let some b := sourceReady src pe.elf | throw "b missing"
  let some roles ← pathNameSource src | throw "no roles"
  let ws := a.f.words ++ a.a.x.val
  let out := emit src ws
  let ⟨q,valid⟩ ← licensedNotes src b a.f.words
  have g : view (emit src (a.f.words ++ b.x.val))=.ok b.v := by simpa only [emit_join] using q.values.1
  let select := CacheRoleMode.selectSchedulesMode force src text b.x.val (a.f.words++b.x.val) b.v b.valid valid b.realize.2.1 g
  let project := CacheRoles.acquireImage src (a.f.words++b.x.val) valid b.v g
  let target ← pathNameSource out
  let some target := target | throw "target absent"
  let obj := CacheObject.sourcePlan src (a.f.words++b.x.val) valid b.n roles target
  let rel := Relocations.observedPair src (a.f.words++b.x.val) b.old b.v b.source g valid
  return s!"cross={stat (CacheRoles.crossSource b)}, select={stat select}, image={stat project}, namecheck={stat (MappedPathSet.check src roles text force out)}, ver={stat (PathVersionNeeds.check src roles out target)}, obj={stat obj}, rel={stat rel}"
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "fixture")
  let src ← IO.FS.readBinFile file
  for mode in [false,true] do IO.println s!"force={mode}: {repr (diagnostic src ".".toUTF8 mode)}"
