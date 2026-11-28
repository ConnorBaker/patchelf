import Pivot
import Named
open Editor Header Dynamic CommandLaw FileReading VersionPivot
open private inBounds frame kept retained from Pivot
open private openDirectory checkedDirectory from Editor.Header
open private format_head from Named
open private parsed from Public
open private options argument fileEdit Word Word.text Word.bytes from Main

set_option linter.unusedSimpArgs false
namespace VersionPivot
private theorem sectionOfDirectory {b : ByteArray} {t : Section.Table × Section.Table} (h : readDirectory b = .ok t) :
    Section.rows b false = .ok t.2 := by
  simp only [readDirectory,openDirectory,checkedDirectory,View.read_source] at h
  cases hc : Header.check (b.extract 0 64) <;> simp [hc,bind,Except.bind] at h
  next _ =>
    cases u : table b (b.extract 0 64) true <;> cases v : table b (b.extract 0 64) false <;>
      simp [u,v,bind,Except.bind,pure,Except.pure] at h
    subst t; simp [Section.rows,hc,v,bind,Except.bind]

/-- Original named owners and the two local windows they select, including the named path check at the end of fileEdit. -/
def prints? (src : ByteArray) (ws : Writes) (name : ByteArray) :
    Option (PLift (printPath? (emit src ws) = .ok (some name))) := do
  let ⟨safe⟩ ← verified (inBounds src ws)
  let ⟨tabs,dir⟩ ← (witness (readDirectory src)).toOption
  let ⟨labels,chosen⟩ ← (witness (Section.stringTable (src.extract 0 64) tabs.2.2)).toOption
  let ⟨labelsKept⟩ ← verified (kept src ws [labels.file])
  let scope := (tabs.2.2,labels.file.bytes src)
  let ⟨d,hd⟩ ← (witness (namedIn scope ".dynamic")).toOption
  let ⟨s,hs⟩ ← (witness (namedIn scope ".dynstr")).toOption
  let atFile (a : Area) := (View.schedule src ws).area a
  let fmt := format (src.extract 0 64)
  let ⟨data,db,sb,endByte,aligned⟩ ← verified (d.kind ≠ 8 ∧ d.file.stop ≤ src.size ∧ s.file.stop ≤ src.size ∧
    (atFile s.file)[(atFile s.file).size-1]? = some 0 ∧ d.file.pos % fmt.width = 0)
  let ⟨words,hw⟩ ← (witness (queryWords fmt (atFile d.file))).toOption
  let ⟨spelling,hp⟩ ← (witness (Dynamic.Named.readPath (atFile s.file) words)).toOption
  let ⟨wanted⟩ ← verified (spelling = name)
  let out := emit src ws
  let ⟨sz,dir',head⟩ := frame safe
  have sc : Section.scope out = .ok scope := by
    simp only [out,Section.scope,sectionOfDirectory (dir'.trans dir),bind,Except.bind,Section.inSections,View.read_source,
      head,chosen,View.area_source,pure,Except.pure,scope,retained labelsKept labels.file (by simp)]
  have fi : format out = fmt := (format_head out).trans (congrArg format head)
  have win (a : Area) : atFile a = a.bytes out := by simp only [atFile,out,View.schedule_eq,View.area_source]
  have result := hp.trans (congrArg Except.ok wanted)
  return ⟨by
    change printPath? out = _
    set_option linter.unusedSimpArgs false in
    simp [printPath?,Dynamic.Named.path?,Dynamic.Named.withPath,withNamedInput,sc,hd,hs,data,sz,db,sb,aligned,endByte,
      fi,←win,hw,result,show out.size = src.size from sz,require,bind,Except.bind,pure,Except.pure]⟩

/-- Ordinary bare in-place argv and its write-error behavior, after the quiet initial read. -/
structure FileResult (src : ByteArray) (text : String) where
  grant : Publication src text.toUTF8
  publishes : ∀ file w env wr, file.startsWith "-" = false → text.startsWith "@" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → Editor.SearchPath.readFile file env = .ok src wr →
    mainBytes ((Fit.argv false file text).map String.toUTF8) w = CommandLaw.writeResult file (emit src grant.writes) wr

def file? (src : ByteArray) (text : String) : Option (FileResult src text) := do
  let c ← fromOriginal? src text.toUTF8
  let ⟨print⟩ ← prints? src c.writes text.toUTF8
  let ⟨some old,oldRead⟩ ← (witness (printPath? src)).toOption | none
  let ⟨(),head⟩ ← (witness (Header.check src)).toOption
  let selected k := c.names.filterMap fun (t,s) => if t == k then some s else none
  let ⟨legacy,modern,older⟩ ← verified (selected 15 = [c.old] ∧ selected 29 = [] ∧ old ≠ text.toUTF8)
  have changed : emit src c.writes ≠ src := fun eq => older (by
    have clash := print
    rw [eq,oldRead] at clash
    injection clash with o
    exact Option.some.inj o)
  return ⟨c,fun file w env wr plain literal quiet read => by
    let fr := emit src c.writes
    have oldAt : (c.names.lookup 29).or (c.names.lookup 15) = some c.old := by
      have h := c.oldName
      cases h₁ : c.names.lookup 29 <;> simp [h₁] at h ⊢ <;> exact h
    have selected := c.action
    change ResolutionCache.edit src (fun _ => pure (c.old != text.toByteArray)) (fun x => edit x (setSearchPath false text.toByteArray)) = _ at selected
    change printPath? (emit src c.writes) = .ok (some text.toByteArray) at print
    simp only [bne] at selected
    have action : fileEdit src (fileCommand (some file) false none false {} false false none (some text.toUTF8)) =
        pure (some fr) := by
      simp [-List.getLast?_filterMap,-beq_iff_eq,fileEdit,fileCommand,c.elected,oldAt,head,
        show c.names.filterMap (fun (t,s) => if t == 15 then some s else none) = [c.old] from legacy,
        show c.names.filterMap (fun (t,s) => if t == 29 then some s else none) = [] from modern,
        c.changed,selected,IO.ofExcept,print,changed,fr,bne,show ByteArray.empty.isEmpty = true from rfl]
    rw [mainBytes_text,singleCommand _ rfl file false false none {} false none (some text.toUTF8)
      (parsed false file text plain literal)]
    exact (atRead _ (readFileMode_quiet quiet read)).trans (publishWrite _ (by rw [action]; rfl))⟩
end VersionPivot
