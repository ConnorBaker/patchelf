import ElfTheory.Removal

open ElfTheory Removal
/-- Construct a witness from the original file. The command is never invoked here. -/
def fromFile (src : ByteArray) (unwanted : List ByteArray) : Option (PLift (Source src unwanted)) := do
  let ⟨o,original⟩ ← (original? src).attach
  if votes : DynamicRows.accepts o.rows (keep o.tables unwanted) then
    let p := o.image unwanted
    let ⟨extra,held⟩ ← (o.support? p.after p.bytes).attach
    if bytes : licensed o p.bytes extra then return ⟨o,original,votes,extra,held,bytes⟩
    else none
  else none

def main : List String → IO UInt32
  | file :: words => do
    let src ← IO.FS.readBinFile file
    let some law := fromFile src (words.map String.toUTF8) | return 1
    have _ := realizes law.down
    return 0
  | _ => return 2
