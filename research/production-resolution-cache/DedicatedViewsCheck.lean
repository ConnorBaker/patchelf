import DedicatedViews
open Editor Editor.Header Editor.ResolutionNote DedicatedViews

def main (paths : List String) : IO Unit := do
  for path in paths do
    let src ← IO.FS.readBinFile path
    let ((_,ps),(_,sections)) ← IO.ofExcept (readDirectory src)
    let names ← IO.ofExcept (Section.inSections src sections)
    let ident ← IO.ofExcept (names.lookup ".note.gnu.build-id".toUTF8)
    let f := format src
    let notes := ps.toList.filter (·.kind == 4)
    let clean (b : ByteArray) := notes.map (fun p => cleanOriginal b b.size f ps p)
    -- Keep both program rows and their widths. Only the 36 original build-ID bytes change.
    let payload := (⟨Array.replicate 14 (120 : UInt8)⟩ : ByteArray) ++ ⟨#[0,0]⟩
    let note := encode f payload
    unless ident.file.len == note.size do throw (IO.userError "unexpected build ID width")
    let control := emit src [(ident.file.pos,note)]
    let actual ← IO.ofExcept (inspect control)
    unless clean src == [false,true] && clean control == [false,false] && actual.runtime.contains payload do
      throw (IO.userError "source row test failed")
    IO.println s!"{path}: original {clean src}, same-size second cache {clean control}, mapped {actual.runtime.map (·.size)}"
