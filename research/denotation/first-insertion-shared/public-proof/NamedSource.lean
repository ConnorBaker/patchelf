import NamedBody
import NamedGeometry
import NamedFile

open Editor Header Dynamic CommandLaw FileReading Wheel

open private Image Image.ps Image.ss Image.strtab Image.pool Image.dynamic Image.active Image.has
  hasProgram prependBody image readings observedAt Image.keptOperands from Editor.Dynamic

namespace FirstName

abbrev Publishes (src out : ByteArray) (path : String) : Prop :=
  ∀ (file : String) w env wr, file.startsWith "-" = false →
    (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env → SearchPath.readFile file env = .ok src wr →
    main ["--set-rpath",path,file] w = writeResult file out wr

private theorem checked (q : SourceCut src) (index : Nat) (path : ByteArray)
    (g : ForcedGeometry.Changed src (NamedGeometry.writes q index)) (roster : NamedGeometry.Roster q index path g)
    (put : prependBody g.before src 29 [path] none false false = .ok (q.output (29,index))) :
    ∃ v, prependChecked src 29 [path] none false false = .ok v ∧ v.val = q.output (29,index) := by
  have geom := g.updated
  rw [NamedGeometry.emitted] at geom
  simp only [prependChecked,witness_ok g.original,witness_ok roster.old,put,witness_ok geom,roster.objects,
    witness_ok roster.fresh,bind,Except.bind,List.length_singleton,roster.names,roster.retained,↓reduceDIte,
    and_self,pure,Except.pure]
  exact ⟨_,rfl,rfl⟩

deriving instance DecidableEq for Area, Entry, Section.Site

/-- Source qualification for the ordinary in-place, literal first SET. A dependent
    return packages all file and command laws without running the writer. -/
def certify (q : SourceCut src) (index : Nat) (path : String) :
    Option (PLift (Publishes src (q.output (29,index)) path ∧
      printPath? (q.output (29,index)) = .ok (some path.toUTF8) ∧
      Prepended src (q.output (29,index)) 29 [path.toUTF8] false)) := do
  let g ← NamedGeometry.certify q index
  let v := g.before
  let ⟨hit,stored⟩ ← (MonadAttach.attach (m := Option) (StringPool.stored (Image.pool v) path.toUTF8))
  let ⟨ix⟩ ← verified (hit.val = index)
  let ⟨(),hd⟩ ← acquire (Header.check src)
  let ⟨original,orig⟩ ← acquire (pathNames? src true)
  let some ns := original | none
  let ⟨st,stop⟩ ← acquire (cellAt (format src) ((Image.dynamic v).file.bytes src) (Image.active v).length)
  let ⟨selected,sel⟩ ← acquire (prefixSite src (worlds v) true)
  let ⟨(),permission⟩ ← acquire (prefixPermission src q.table.2 q.site.table.2 q.site.entry (q.xs++q.ys) [(29,index)]
    (prefixPayload src q.site.entry (q.xs++q.ys) [(29,index)] q.xs.length) (worlds v) q.xs.length)
  let ⟨select⟩ ← verified (selected = (q.site,q.table))
  let ⟨head,ending,fit,legacy,modern,program,cache,clean,zero,nonempty,room⟩ ← verified
    (q.xs = [] ∧ q.ys = q.ys.dropLast ++ [st] ∧ index < 256^(format src).width ∧
    Image.has v 15 = false ∧ Image.has v 29 = false ∧ hasProgram (Image.ps v) = true ∧ cacheMarker src = false ∧
    0 ∉ path.toUTF8.data ∧ (StringPool.lookup (Image.pool v) 0).toOption = some .empty ∧
    path.toUTF8 ≠ .empty ∧ ((Image.active v).length+1+1)*(2*(format src).width) ≤ (Image.dynamic v).file.len)
  let ⟨written,lit,present,l,m⟩ ← verified ((path.toUTF8.isEmpty = false) ∧
      path.startsWith "@" = false ∧ original = some ns ∧
      ns.filterMap (fun x => if x.1 == 15 then some x.2 else none) = [] ∧
      ns.filterMap (fun x => if x.1 == 29 then some x.2 else none) = [])
  have selector : prefixSite src (worlds v) true = .ok (q.site,q.table) :=
    sel.trans (congrArg Except.ok select)
  have permit : q.permits (29,hit.val) (worlds v) := ix ▸ permission
  have put := body q v path.toUTF8 hit head ending stop legacy modern program cache clean (okOfSome zero)
    nonempty stored (ix ▸ fit) room selector permit
  let rs ← NamedGeometry.observeCut q index path.toUTF8 g
  let ⟨printed⟩ ← ResidentFile.certifyPrinted q index path.toUTF8
  return ⟨by
    rw [ix] at put
    obtain ⟨o,edited,h⟩ := checked q index path.toUTF8 g rs put
    refine ⟨?_,printed,h ▸ o.property⟩
    intro file w env wr plain quiet read
    simpa only [h] using ResidentFile.publish file path plain lit written hd
      (orig.trans (congrArg Except.ok present)) cache l m edited (h ▸ printed) quiet read⟩

end FirstName

#print axioms FirstName.certify
