import CacheModePlan
open Patchelf Patchelf.Elf Patchelf.CLI ClassView StoredNeeded CacheFitImage.TwoMode ResolutionCache.Phases
def bytes? : Except CliError RunResult → Option ByteArray
  | .ok (.bytes b) => some b
  | _ => none
def probe (src text known : ByteArray) (force : Bool) : Except String String := do
  let pe ← (parse src).mapError (fun _ => "parse")
  let body := (FileTrailer.split src pe.elf).body
  let some a := sourceReady body pe.elf | throw "cache"
  let clean := emit body a.x.val
  let some ⟨mid,_⟩ := typedReadSource body a.x.val a.valid a.enough pe.elf pe.isValid a.n | throw "cache typed"
  let e := mid.elf
  let v ← (Adapter.ofElfFile e).mapError fun _ => "adapter"
  let rows := (e.dynamic.getD #[])
  let some i := finalTagIndex rows .runpath | throw "run"
  let some r := rows[i]? | throw "row"
  let some (bounds,slot) := exclusiveSlotAt? clean e v r none (some text) | throw "bounds"
  let opt := options "edited" false force
  let fr := NoteFrame.common (ResolutionCache.Projection.kept a.after)
  let contrary := bytes? (flagPathResult opt (cachedState clean mid (.common [])) text)
  let actual := bytes? (flagPathResult opt (cachedState clean mid fr) text)
  let early := cacheFreePath? opt clean text false fr
  let cv ← view clean
  let stored := StoredRunpath.setWithCapacity cv clean text
  let placed := replaceSlot clean text force 4096
  let cls := setClassPath clean text force none 4096 false
  let why {a : Type} (x : Except String a) := match x with | .ok _ => "ok" | .error msg => msg
  let same := bytes? (replacePathRowsBytes opt clean e text)
  let conv := bytes? (replaceMultiplePathsBytes opt clean e text)
  let some st := e.dynstrIdx.bind (e.sections[·]?) | throw "pool"
  let some dy := e.dynamicIdx.bind (e.sections[·]?) | throw "dynamic"
  let nominal := if force then Encoder.splice clean (dy.offset.val+i*16) (Writer.writeU64 DynTag.rpath.encodeU64) else clean
  let predicted := rewritePathRange nominal (st.offset.val+bounds.1) (st.offset.val+bounds.2) text
  return s!"force={force} bounds={bounds} slot={slot.isSome} canonicalClean={encodeBody e == clean} early={early.isSome} stored={why stored} replaceSlot={why placed} class={why cls} contraryEqualsActual={contrary == actual} contraryEqualsRows={contrary == same} earlyEq={early == actual} sameEq={same == actual} convEq={conv == actual} predictedEq={actual == some predicted} knownEq={actual == some known} cleanSize={clean.size} actualSize={actual.map ByteArray.size}"
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "directory")
  let src ← IO.FS.readBinFile (dir++"/cached-consumer.so")
  for (force,f) in [(false,"ordinary.so"),(true,"forced.so")] do
    let out ← IO.FS.readBinFile (dir++"/"++f)
    IO.println (← IO.ofExcept (probe src ".".toUTF8 out force))
