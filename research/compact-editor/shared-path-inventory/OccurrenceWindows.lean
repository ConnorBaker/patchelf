import ElfTheory.Addition
import ElfTheory.TableReplacement

/-!
Run in a disposable output directory with the selected theory on LEAN_PATH. Give
`--run` this file and `first <stock-libshared-rpath.so>`, then `grow first-public.so`.
The `rows` and `dep` controls take a same-mode duplicate RUNPATH and a versioned
libold.so client, respectively. The latter writes in an existing `version/` directory.

`publicFirst` evaluates the public SlotReads conjuncts on this case and writes
the candidate even if a printed Boolean is false. Its symbol is read at the newly
bound table. The extra raw subscriber reads a fixed byte in the original file.
For the relocated second SET, the raw hold at 1762 is already in the source.
The active-copy hold at 1911 applies after staging. The stage reads 101 there,
whereas the original file reads zero. `lastWord` is for same-mode physical rows.
The range grants and extra observations in this replay are research inputs.
-/

open ElfTheory Editor.Header ElfTheory.NeededRead ElfTheory.NeededPool
namespace Window
def paths (l : NeededRead.Layout) := l.refs.filter (fun r => r.role == .rpath || r.role == .runpath)
def lastWord (l : NeededRead.Layout) := ((paths l).map (·.word.pos)).max?.getD 0
def mutation (last : Nat) (new : ByteArray) (r : Ref) : Family.Demand :=
  ⟨(r.word.pos,r.word.len),r.pool,fun x =>
    if (r.role == .runpath || r.role == .rpath) && r.word.pos == last then new else x⟩

def covers (a : Area) (i : Nat) := a.pos ≤ i && i < a.stop

def solve (src : ByteArray) (l : NeededRead.Layout) (new : ByteArray) (w : Area) (q : Bytes) (keep : List Nat) (oldGrant : Nat → Bool := fun _ => false) := do
  let demand := mutation (lastWord l) new
  let active := writableBy l l.refs (fun (r : Ref) => (r.word.pos,r.word.len)) w keep
  let license := license src.size (fun i => src[i]?.getD 0) fun i =>
    active i || oldGrant i && !keep.contains i && !l.frame.any (covers · i)
  guard (q.all license)
  let selected ← select? (l.refs.map (Family.options src l l.refs demand w keep)) q
  return Coordinates.emit src selected

def mask? (src : ByteArray) (l : NeededRead.Layout) (targets : List Area) : Option (List Area) := do
  let orig ← Removal.original? src
  let physical ← Removal.subscribers? src orig.root orig.rows targets
  let usual := PoolUses.query src.size l
  let raw := PoolUses.queryWith targets src.size l
  let _ ← (usual.run src).toOption
  let _ ← (raw.run src).toOption
  let other := l.refs.filter fun r => !((r.role == .rpath || r.role == .runpath) && r.word.pos == lastWord l)
  let names ← other.mapM fun r => do
    let i ← Word.readAt src r.word.pos r.word.len
    let n ← r.name src
    return Area.mk (r.pool.pos+i) (n.size+1)
  let sons ← [orig.root.strings,orig.root.linked,l.pool].mapM fun st =>
    (NeededRead.values orig.rows 14).mapM fun i => do
      let n ← Indirect.spelling (st.bytes src) i
      return Area.mk (st.pos+i) (n.size+1)
  return physical ++ usual.spans src ++ raw.spans src ++ l.frame ++ names ++ sons.flatten

def stage (src new : ByteArray) (moved : Bool) : IO Unit := do
  let some l := VersionOwners.Runtime.route src | return
  let some r := (paths l).find? (·.word.pos == lastWord l) | return
  let some idx := Word.readAt src r.word.pos r.word.len | return
  let some old := r.name src | return
  let pos := r.pool.pos+idx
  let some inp := TableReplacement.acquire? src (fun role x => if role == .runpath || role == .rpath then new else x) | return
  let some p := inp.prepare? moved | do IO.println s!"prepare {moved} refused"; return
  let mid := p.fields.materialize src p.length
  let base := TableExtent.original p.original
  let copy : Area := ⟨p.fields.target.pos,base.len⟩
  let sites := base :: p.original.refs.map (·.word) ++ p.fields.sites
  let kept := (PoolUses.query mid.size p.layout).spans mid ++ (PoolUses.queryWith sites mid.size p.layout).spans mid ++ p.layout.frame
  let retired : Area := ⟨pos,old.size+1⟩
  let duplicate : Area := ⟨copy.pos+idx,old.size+1⟩
  let some oldMask := mask? src l [retired] | do IO.println "old mask refused"; return
  let some activeMask := mask? mid p.layout [retired,duplicate] | do IO.println "active mask refused"; return
  let oldGrant := fun i => covers retired i && !oldMask.any (covers · i)
  let whole : Area := ⟨0,p.layout.pool.len⟩
  let w : Area := ⟨base.len,p.length-base.len⟩
  let x := ByteArray.mk (Array.replicate old.size (88:UInt8))
  let some q := Spelling.requirements pos (old.size+1) 0 x | return
  let some qc := Spelling.requirements (copy.pos+idx) (old.size+1) 0 x | return
  let zero := Word.requestAt pos 0 (old.size+1)
  let zeroPaid := zero.all (license src.size (fun i => src[i]?.getD 0) oldGrant)
  let originalPaid := q.all (license src.size (fun i => src[i]?.getD 0) oldGrant)
  IO.println s!"originalPaid {originalPaid}"
  IO.println s!"mode {moved} src {base.pos}/{base.len} active {p.layout.pool.pos}/{p.layout.pool.len} path {pos}/{old.size} copyPath {copy.pos+idx}"
  for (n,fs,win,seed,keep) in [("original",base::copy::kept,w,[],[]),("released",kept,whole,q,[]),("bothOrigins",kept,whole,q++qc,[]),("active",kept,whole,qc,[]),
      ("fullPrefix",base::copy::kept,whole,q,[]),("rawByte",kept,whole,q,[pos+3]),
      ("permissionOnly",kept,whole,[],[]),("twoGrants",activeMask++kept,whole,q++qc,[]),
      ("graded",activeMask++kept,whole,zero++qc,[]),("gradedOld",activeMask++kept,whole,zero++qc,[pos+3]),("gradedActive",activeMask++kept,whole,zero++qc,[duplicate.pos+3]),
      ("twoGrantsRaw",activeMask++kept,whole,q++qc,[pos+3]),("twoGrantsActiveRaw",activeMask++kept,whole,q++qc,[duplicate.pos+3])] do
    let result := if n.startsWith "twoGrants" && !originalPaid || n.startsWith "graded" && !zeroPaid then none else solve mid {p.layout with frame := fs} new win seed keep (if n.startsWith "twoGrants" || n.startsWith "graded" then oldGrant else fun _ => false)
    match result with
    | some out =>
      let agrees := ((paths p.layout).find? (·.word.pos == lastWord p.layout)).bind (·.name out) == some new
      let xs := out.extract pos (pos+old.size) == x
      IO.println s!"{n}: some, new={agrees}, XsAtOld={xs}, origByte={out[pos+3]?.getD 0}"
      if n == "graded" && agrees then IO.FS.writeBinFile s!"{new.size}-graded-{moved}.so" out
      if n == "twoGrants" && agrees then IO.FS.writeBinFile s!"{new.size}-two-{moved}.so" out
    | none => IO.println (n++": none")

def publicFirst (src new : ByteArray) : IO Unit := do
  let some l := VersionOwners.Runtime.route src | return
  let some r := (paths l).find? (·.word.pos == lastWord l) | return
  let some i := Word.readAt src r.word.pos r.word.len | return
  let some old := r.name src | return
  let some p := Addition.prepare? src [new] .runpath | return
  let pos := r.pool.pos+i
  let zero := ByteArray.mk (Array.replicate (old.size+1) (0:UInt8))
  let ws := p.input.writes ++ [(pos,zero)]
  let out := emit src ws
  let o := p.input.original
  let some f := Removal.original? out | do IO.println "fresh refused"; return
  let some before := Addition.Selection.runpath.read o | return
  let sel := (Removal.roleNames 29 f.tables f.rows == some (before.map (fun ns => ns.dropLast ++ [new])))
  let frame := decide (Addition.Selection.runpath.pathFrame o f.tables f.rows)
  let seen := Addition.enrolled? o f.rows ws false true true
  let equal := seen.any (fun ss => ss.all (fun a => a.bytes out == a.bytes src))
  let paid := seen.any (fun ss => preserves src ss ws)
  let extra := preserves src [⟨pos+3,1⟩] ws
  let roots := f.root.named.file == o.root.named.file && f.root.runtime.va == o.root.runtime.va && LoadMapping.agrees o.root.programs f.root.programs
  IO.println s!"public f={pos} selected={sel} frame={frame} lines={f.lines == o.lines} location={roots} size={out.size == src.size} enrolled={seen.isSome} final={equal} paid={paid} raw={extra}"
  IO.FS.writeBinFile "first-public.so" out

def immediate (src new : ByteArray) (file : String) : IO Unit := do
  let some l := VersionOwners.Runtime.route src | return
  let rs := paths l
  let all := l.refs
  IO.println s!"sites {(rs.map (·.word.pos))}"
  for (n,dem) in [("ordered",mutation (lastWord l) new),("role",VersionEdit.demand (fun k x => if k == .runpath then new else x))] do
    let out := Family.realize? src l all dem ⟨0,0⟩ []
    IO.println s!"{n} {(out.bind fun b => rs.mapM (fun r => r.name b)).map fun xs => xs.map (fun b => String.fromUTF8! b)}"
    if let some b := out then IO.FS.writeBinFile (file++"-"++n++".so") b

def dep (src : ByteArray) : IO Unit := do
  let some l := VersionOwners.Runtime.route src | return
  let sub x := if x == "libold.so".toUTF8 then "libnew.so".toUTF8 else x
  for (n,op) in [("both",VersionEdit.change sub),("crossed",fun k x => if k == .needed then sub x else x)] do
    let out := Family.realize? src l l.refs (VersionEdit.demand op) ⟨0,0⟩ []
    if let some b := out then IO.FS.writeBinFile ("version/"++n++".so") b
    IO.println s!"{n} {out.isSome}"
end Window

def main (args : List String) : IO Unit := do
  let [mode,file] := args | return
  let src ← IO.FS.readBinFile file
  match mode with
  | "first" =>
    let new := "a_very_big_rpath_that_is_larger_than_original".toUTF8
    Window.publicFirst src new
    Window.stage src new false
    Window.stage src new true
  | "grow" =>
    let new := "a_very_big_rpath_that_is_larger_than_original__even_larger".toUTF8
    Window.stage src new false
    Window.stage src new true
  | "rows" => Window.immediate src "foo".toUTF8 file
  | _ => Window.dep src

