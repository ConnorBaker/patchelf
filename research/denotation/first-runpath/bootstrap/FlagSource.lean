import FlagFile
import FileReading
open Editor Header Dynamic FileReading
deriving instance DecidableEq for Area, Entry, Section.Site

/-- Instantiate the registered FLAGS_1 file theorem from original cells and original permissions. -/
def fromOriginal (src : ByteArray) : Option (ExistingFlag src) := do
  let ⟨(s,t),hd⟩ ← (witness (prefixSite src)).toOption
  let ⟨named,hn⟩ ← (witness (Section.site src ".dynamic".toUTF8)).toOption
  let ⟨same⟩ ← verified (named = s)
  let f := format src
  let w := f.width
  let a := s.entry.file
  let rows ← (wordsIn f (a.bytes src)).toOption
  let xs := rows.dropLast
  let stop ← rows.getLast?
  let i ← xs.findIdx? (·.1 == flags1)
  let ⟨inside⟩ ← verified (i < xs.length)
  let start := i*(2*w)
  let head := src.extract 0 a.pos
  let data := a.bytes src
  let left := data.extract 0 start
  let tag := data.extract start (start+w)
  let was := data.extract (start+w) (start+2*w)
  let tail := data.extract (start+2*w) data.size
  let post := src.extract a.stop src.size
  let body := (left++tag)++was++tail
  let old := xs++[(0,stop.2)]
  let n := data.size / (2*w)
  let v := xs[i].2 ||| nodeflib
  let ⟨file,szL,szT,szW,whole,room,area,apart,free,active,cells,endRow,ix,effective,changed,perm,wire⟩ ←
    verified (src = head++body++post ∧ left.size = start ∧ tag.size = w ∧ was.size = w ∧
      body.size = n*(2*w) ∧ xs.length < n ∧ a = ⟨head.size,body.size⟩ ∧
      (s.names.stop ≤ head.size ∨ head.size+body.size ≤ s.names.pos) ∧ directoryFree src head.size body.size ∧
      xs.all (·.1 != 0) ∧ (∀ j : Fin xs.length, (cellAt f body j).toOption = some xs[j]) ∧
      (cellAt f body xs.length).toOption = some (0,stop.2) ∧
      old.findIdx? (·.1 == flags1) = some i ∧
      ((flagWords old).findRev? (·.1 == flags1)).any (fun r => r.2 &&& nodeflib != 0) ∧
      v ≠ xs[i].2 ∧ (flagPermission src t.2 s.table.2 s.entry old i v).toOption = some () ∧
      (cellAt f (tag++f.encode v w) 0).toOption = some (xs[i].1,v))
  return ⟨head,left,tag,was,tail,post,s,t,xs,stop.2,n,i,inside,f,rfl,file,szL,szT,szW,whole,room,area,
    same ▸ hn,hd,apart,free,fun r member => by simpa using (List.all_eq_true.mp active r member),
    fun j hj => okOfSome (cells ⟨j,hj⟩),okOfSome endRow,ix,effective,changed,okOfSome perm,okOfSome wire⟩

/-- The glibc bootstrap allows FLAGS_1 to be absent, zero, or NOW alone. -/
def bootstrapFlags (rows : List WordRow) : Bool :=
  (rows.findRev? (·.1 == flags1)).all fun r => r.2 == 0 || r.2 == 1

private theorem flags_disagree {rows : List WordRow}
    (enabled : (rows.findRev? (·.1 == flags1)).any (fun r => r.2 &&& nodeflib != 0)) :
    bootstrapFlags rows = false := by
  unfold bootstrapFlags
  cases h : rows.findRev? (·.1 == flags1) with
  | none => rw [h] at enabled; contradiction
  | some row =>
    simp only [h,Option.any_some] at enabled
    have nonzero : row.2 ≠ 0 := by rintro zero; simp [zero,nodeflib] at enabled
    have notNow : row.2 ≠ 1 := by rintro now; rw [now] at enabled; exact Bool.noConfusion enabled
    change (row.2 == 0 || row.2 == 1) = false
    simp [nonzero,notNow]

/-- Every registered existing-FLAGS_1 source predicts an active table that the
    same glibc bootstrap flag reader must reject if it elects these words. -/
theorem differentTableRequired (q : ExistingFlag src) :
    (prefixWords q.output).map bootstrapFlags = .ok false := by
  rw [(noDefaultLib_existing q).2.2]
  exact congrArg Except.ok (flags_disagree q.effective)

/-- This is the registered ordinary file law specialized to the witnessed source. -/
example (q : ExistingFlag src) (file : String) (plain : file.startsWith "-" = false)
    (head : Header.check src = .ok ()) (read : ∀ d b t, CommandLaw.readFileMode file w = .ok (d,b) t → b = src)
    (keep : Bool) : main (CommandLaw.flagArgs file keep) w = CommandLaw.writeMode file q.output w :=
  (CommandLaw.noDefaultLib_mode file plain q head read keep).1

def predict (source output : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile source
  let some q := fromOriginal src | throw (IO.userError "source did not qualify")
  let .ok () := Header.check src | throw (IO.userError "invalid header")
  IO.FS.writeBinFile output q.output
