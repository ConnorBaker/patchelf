import Patchelf.Elf.StoredNeeded
import Patchelf.Elf.ClassPlacement
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded

def only (rows : Array (Nat × Nat)) (tag : Nat) : Except String Nat := do
  let i ← uniqueIndex rows (fun x => x.1 == tag) "dynamic tag"
  let some (_,v) := rows[i]? | throw "missing value"
  return v

def pageRead (src : ByteArray) (layers : List LoadPages) (addr len : Nat) : Except String ByteArray := do
  let mut bytes := ByteArray.empty
  for i in [:len] do
    let origin ← initialOffset layers src.size (addr+i)
    bytes := bytes.push ((origin.bind (src[·]?)).getD 0)
  return bytes

def physicalSources (pages : List LoadPages) (src : ByteArray) (addr size : Nat) :=
  (List.range size).mapM fun j => initialOffset pages src.size (addr+j)

def physicalWindow (origin : Nat) (size : Nat) :=
  (List.range size).map fun j => some (origin+j)

def select (src : ByteArray) := do
  let v ← view src
  let some pages := v.i386Pages src | throw "i386 source required"
  let f := v.format
  let dyn ← v.section src ".dynamic"
  let linked ← v.section src ".dynstr"
  let j ← uniqueIndex v.segments (·.kind == 2) "DYNAMIC"
  let dynamic := f.field src f.program (v.phBase j)
  let runtime ← pageRead src pages (dynamic .address) (dynamic .fileSize)
  let rr ← f.rows runtime ⟨0,runtime.size⟩
  let rows ← f.rows src dyn.file
  let k ← uniqueIndex rows (·.1 == 29) "section RUNPATH"
  let offset := f.dynamic.locate .value (dyn.file.pos+k*f.dynamic.size)
  let rk ← uniqueIndex rr (·.1 == 29) "runtime RUNPATH"
  let rword := f.dynamic.locate .value (dynamic .address+rk*f.dynamic.size)
  let indexOrigins ← physicalSources pages src rword.pos rword.len
  need ((← only rr 29) == (← only rows 29)) "path indices differ"
  let va ← only rr 5
  let size ← only rr 10
  let real ← pageRead src pages va size
  let i ← only rr 29
  let site : Site := ⟨false,offset,⟨real⟩,⟨linked.file.bytes src⟩⟩
  let some rpos ← initialOffset pages src.size (va+i) | throw "runtime path in zero memory"
  let some old := site.runtime.lookup i | throw "invalid runtime text"
  need ((← physicalSources pages src (va+i) (old.size+1)) == physicalWindow rpos (old.size+1))
    "contiguous mirror requires all elected path origins"
  let s ← v.section src ".symtab"
  let some strings := v.sections[s.link]? | throw "bad static symbol string section"
  let word := f.symbol.locate .name (s.file.pos+7*f.symbol.size)
  let sym := f.read src word.pos word.len
  let some name := (StringTable.mk (strings.file.bytes src)).lookup sym | throw "bad retained static name"
  let some st := v.sections[v.names]? | throw "section names"
  let tableDeps (origins : List (Option Nat)) (skip : Nat) :=
    origins.zipIdx.filterMap fun (pos,n) =>
      if n < skip || skip+f.word ≤ n then Option.map (⟨·,1⟩ : Nat → Span) pos else none
  let dynSources ← physicalSources pages src (dynamic .address) (dynamic .fileSize)
  let reads := [st.file,v.ehdr,v.pht,v.sht,word,⟨strings.file.pos+sym,name.size+1⟩] ++
    tableDeps (physicalWindow dyn.file.pos dyn.file.len) (offset.pos-dyn.file.pos) ++
    tableDeps dynSources (rword.pos-dynamic .address)
  return (v,site,linked.file.pos,rpos,va,pages,indexOrigins,i,name,reads)

def construct (src : ByteArray) (writes : Words) (reads : List Span) :
    Option { out : ByteArray // (∀ w ∈ writes, w.1.bytes out = w.2) ∧
      ∀ s ∈ reads, s.bytes out = s.bytes src } :=
  if h : Licensed src writes reads then
    some ⟨emit src writes,fun _ mem => emit_word h mem,fun _ mem => emit_read h mem⟩
  else none

def runCase (src : ByteArray) (wanted : ByteArray) : Except String (ByteArray × ByteArray × String) := do
  let (v,site,base,rpos,va,pages,indexOrigins,index,name,reads) ← select src
  let spos := base+index
  let some pair := site.names index | throw "no path"
  need (pair.1 == pair.2 && wanted.size == pair.1.size) "matched-length equal original path required"
  let text := wanted.push 0
  let ws : Words := [(⟨spos,text.size⟩,text),(⟨rpos,text.size⟩,text)]
  let common := site.choose (wanted,wanted)
  let mirror := construct src ws (site.word :: (indexOrigins.filterMap id).map (⟨·,1⟩ : Nat → Span) ++ reads)
  let (selected,bytes) ← match mirror with
    | some good => pure ("mirror",good.val)
    | none => do
      let some code := common | throw "no stored common index"
      let word := StoredNeeded.encode v.format site.word.len code
      let mut rw : Words := [(site.word,word)]
      for (origin,j) in indexOrigins.zipIdx do
        let some byte := word[j]? | throw "runtime index encoding has the wrong width"
        if let some pos := origin then rw := (⟨pos,1⟩,ByteArray.mk #[byte]) :: rw
        else need (byte == 0) "runtime zero-backed index lane is unwriteable"
      let runtime ← physicalSources pages src (va+code) text.size
      let keep := (⟨base+code,text.size⟩ : Span) :: (runtime.filterMap id).map (⟨·,1⟩ : Nat → Span) ++ reads
      let some good := construct src rw keep | throw "no retained assignment"
      pure ("repoint",good.val)
  return (emit src ws,bytes,
    s!"selected={selected} origins={spos},{rpos} name={name.data.toList} index={index} stored={repr common} mirror={mirror.isSome}")

def main (args : List String) : IO Unit := do
  let [src,outMirror,outRepoint] := args | throw (IO.userError "source mirror repoint")
  let old ← IO.FS.readBinFile src
  let (mirror,repoint,report) ← IO.ofExcept (runCase old "$ORIGIN/b".toUTF8)
  IO.println report
  for (label,bytes) in [("source",old),("mirror",mirror),("selected",repoint)] do
    let (_,s,_,_,_,_,_,i,n,_) ← IO.ofExcept (select bytes)
    let some pair := s.names i | throw (IO.userError "no path")
    IO.println (repr (label,i,pair.1.data.toList,pair.2.data.toList,n.data.toList))
  IO.FS.writeBinFile outMirror mirror
  IO.FS.writeBinFile outRepoint repoint
