import DirectRetention
import FreeCell
open Patchelf Elf ClassView StoredNeeded MappedPathSet DirectRelocations

private abbrev withProof (r : Except String α) : Except String {x // r = .ok x} :=
  MonadAttach.attach (m := ExceptT String Id) r

def claim (src : ByteArray) (ws : Words) : Except String (PLift (RetainedDirect.Kept src (emit src ws))) := do
  let ⟨v,h⟩ ← withProof (view src)
  let ⟨f,id⟩ ← withProof (identify src)
  if fOK : Licensed src ws (DormantFrame.footprint src f) then
    RetainedDirect.original src ws v h ((DormantFrame.view_emit_footprint src ws f id fOK).trans h)
  else throw "changed original metadata"

def check (label : String) (src : ByteArray) (ws : Words) (conservative := false) : IO Unit := do
  let tick ← IO.monoNanosNow
  let qualified := match claim src ws with | .ok _ => "OK" | .error e => e
  let elapsed := (←IO.monoNanosNow)-tick
  let start ← IO.monoNanosNow
  let out := emit src ws
  let actual := retainRuntimeRelocations src out
  let l := osPathPayloads src
  let r := osPathPayloads out
  let os := match l,r with | .ok a,.ok b => a==b | _,_ => false
  IO.println s!"{label} {qualified} | {reprStr actual} OS={os} writes={ws.length} costNS={elapsed}/{(←IO.monoNanosNow)-start}"
  if conservative then
    unless qualified != "OK" && actual.isOk && os do throw (IO.userError "expected conservative refusal")
  else unless (qualified=="OK") == (actual.isOk && os) do throw (IO.userError "fixture discriminator mismatch")

def main (args : List String) : IO Unit := do
  let name::va::mask::expected := args | throw (IO.userError "file VA mask")
  let src ← IO.FS.readBinFile name
  let va := va.toNat!; let mask := mask.toNat!.toUInt8
  let text := "$ORIGIN/new".toUTF8; let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
  let some roles ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing name source")
  let p ← IO.ofExcept (prepare src roles 29 true text.isEmpty)
  let some (_,ws) ← IO.ofExcept (planPathIndices p.format src text p.sites (fun _ => true) p.fixed p.reads) |
    throw (IO.userError "no stored index")
  let (v,ls) ← IO.ofExcept (SourceWindow.mapped src)
  let a ← IO.ofExcept (v.runtimeOrigin (some ls) src (va-31) 63)
  let pos := a.pos+31
  let out := emit src ws
  let i : Fin out.size ← if h : pos<out.size then pure ⟨pos,h⟩ else throw (IO.userError "outside image")
  let opt := SourceWindow.preferred out key i src[pos]! mask
  let some e := (v.dynamicExtents src v.pht.pos)[0]? | throw (IO.userError "missing PT_DYNAMIC")
  let area ← IO.ofExcept (v.backing src e.pos (e.len/v.format.dynamic.size*v.format.dynamic.size))
  let rows ← IO.ofExcept (v.format.rows src area)
  let records := supports v src rows
  let payloads := StoredRunpath.payloadSpans v
  IO.println s!"original {name} rows={rows.size} relocationTags={reprStr (rows.filter (fun r => tags.contains r.1))} nonemptyRecords={reprStr (records.map (·.len))} os={reprStr (payloads.map (·.len))}"
  check "template" src ws
  for b in opt.toList do
    let ws' := SourceWindow.cell pos b::ws
    check s!"chosen-byte-{b}" src ws'
    for ref in expected do
      unless (←IO.FS.readBinFile ref)==emit src ws' do throw (IO.userError "different registered output")
      IO.println "emitted-equals-registered-package true"
  if let some i := rows.findIdx? (·.1==0x6ffffff9) then
    let atVal := (v.format.dynamic.locate .value (area.pos+i*v.format.dynamic.size)).pos
    check "RELACOUNT-changed" src [SourceWindow.cell atVal (src[atVal]! ^^^ 1)]
  if let some i := rows.findIdx? (·.1==12) then
    let atVal := (v.format.dynamic.locate .value (area.pos+i*v.format.dynamic.size)).pos
    check "INIT-value-changed" src [SourceWindow.cell atVal (src[atVal]! ^^^ 1)]
    let atTag := (v.format.dynamic.locate .tag (area.pos+i*v.format.dynamic.size)).pos
    check "INIT-to-FINI-tag" src [SourceWindow.cell atTag 13] true
  for (role,spans) in [("relocation",records),("OS",payloads)] do
    if let some s := spans.find? (fun s => 0<s.len && s.pos<src.size) then
      let b := src[s.pos]!
      check (role++"-same") src (SourceWindow.cell s.pos b::ws)
      check (role++"-changed") src (SourceWindow.cell s.pos (b^^^1)::ws)
