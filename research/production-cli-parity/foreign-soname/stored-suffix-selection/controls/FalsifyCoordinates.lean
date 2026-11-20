import ForeignObserve

def watch (source edited : ByteArray) : Except String String := do
  let a ← pick source
  let b ← pick edited
  let idx := a.linked.names[0]!.1
  let original := a.linked.names[0]!.2
  let literal := fun bs => (Patchelf.Elf.StringTable.mk (a.area.strings.bytes bs)).lookup idx
  let off := a.area.strings.pos+idx
  let into := b.area.strings.pos+idx
  let oldOnly := edited.set! off 88
  let activeOnly := edited.set! into 88
  let oldRead ← pick oldOnly
  let activeRead ← pick activeOnly
  let stable := a.actual.retained oldRead.actual && a.linked.retained oldRead.linked && a.runtime == oldRead.runtime
  let sensitive := !a.actual.retained activeRead.actual && !a.linked.retained activeRead.linked && a.runtime != activeRead.runtime
  unless original == "libz.so.1".toUTF8 && stable && sensitive && literal oldOnly != literal edited &&
    literal activeOnly == literal edited && activeRead.linked.names[0]!.2 == "Xibz.so.1".toUTF8 do
    throw "coordinate control was not discriminating"
  return s!"original_base_file={off}, new_base_file={into}, original_only_edit_preserved_selected_definitions={stable}, active_only_edit_changed_selected_definitions={sensitive}"

def main (args : List String) : IO Unit := do
  let [s,t] := args | throw (IO.userError "source target")
  match watch (← IO.FS.readBinFile s) (← IO.FS.readBinFile t) with
  | .ok x => IO.println x
  | .error e => throw (IO.userError e)
