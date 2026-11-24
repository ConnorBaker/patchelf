import PngPlacement
import Editor.ResolutionCache
open Editor Header Dynamic ResolutionNote PngPlacement
open private storage from Editor.ResolutionNote

private def runCase (source final : String) : IO Unit := do
  let src ← IO.FS.readBinFile source
  let out ← IO.FS.readBinFile final
  let ((pt,ps),(st,ss)) ← IO.ofExcept (readDirectory src)
  let some names ← IO.ofExcept (namedNames? src) | throw <| IO.userError "missing named dependencies"
  let desc ← IO.ofExcept (← ResolutionSearch.descriptor names)
  let body := encode (format src) desc
  let (m,observed) ← IO.ofExcept (storage src ps ss)
  let spans := observed ++ (ss.toList.filter (·.kind != 8)).map (·.file) ++
    (ps.toList.filter fun p => p.kind != 1 && p.kind != 6).map (·.file)
  let md := [Area.mk 0 (format src).headerSize,pt,st]
  unless (resource src body.size ps ss md m spans).isSome do throw <| IO.userError "original placement unavailable"
  let ws := assignment src body
  let actual ← IO.ofExcept (freshPlace src body ps ss md m spans 4 none (some 4))
  unless actual == (524904,524904,ws) && preserves src spans ws do throw <| IO.userError "different fresh assignment"
  let eqSize : ByteArray := ⟨Array.replicate body.size 90⟩
  unless (← IO.ofExcept (freshPlace src eqSize ps ss md m spans 4 none (some 4))) == (524904,524904,assignment src eqSize)
    && preserves src spans (assignment src eqSize) do throw <| IO.userError "content-dependent allocation"
  let middle := emit src ws
  unless middle.extract 524904 (524904+body.size) == body && out.extract 524904 (524904+body.size) == body &&
      (← IO.ofExcept (publish src desc)) == out do throw <| IO.userError "published body differs"
  let (table,staged) ← IO.ofExcept (Section.rows middle true)
  let some note := staged.back? | throw <| IO.userError "missing staged carrier"
  unless table.pos == 524288 && staged.size == 11 && note.kind == 4 && note.file.len == 0 &&
      ps.all (·.kind != 4) do throw <| IO.userError "unexpected intermediate or original carrier"
  unless (resource src body.size ps ss md m (⟨32,1⟩::spans)).isNone &&
    (resource src body.size ps ss md {m with destinations := ⟨524288,1⟩::m.destinations} spans).isNone &&
    (resource src body.size ps ss md m (⟨56,1⟩::spans)).isNone do throw <| IO.userError "source guard ignored"
  IO.println s!"descriptor {desc.size}, payload {body.size}, file/VA {actual.1}/{actual.2.1}, (offset,length)={ws.map fun (i,b) => (i,b.size)}, spans={spans.length}, destinations={m.destinations.length}, staged={middle.size}, final={out.size}"

def main : List String → IO Unit
  | [source,final] => runCase source final
  | _ => throw <| IO.userError "expected post-SHRINK source and final BUILD output"
