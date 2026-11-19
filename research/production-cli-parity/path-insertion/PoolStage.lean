import PoolRead
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.ProductionInsertion

deriving instance DecidableEq for Except, Span, ClassView.Section

private def establish (p : Prop) [Decidable p] : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error "preceding stage did not establish a required premise"

private def checked {α : Type} (x : Except String α) : Except String { y // x = .ok y } :=
  match x with
  | .ok y => .ok ⟨y,rfl⟩
  | .error e => .error e

private def certify (stage sourcePool : ByteArray) (off va load : Nat) (s : String)
    (oldRows : Array (Nat × Nat)) (refs : Array (Nat × ByteArray)) :
    Except String (PLift (let output := copyPool (sourcePool ++ s.toUTF8.push 0) stage off
      let expected := refs.push (29,s.toUTF8)
      (do let v ← view output
          return (← v.dynamicStrings output, ← runtimeStrings v output)) =
        (.ok (expected,expected) : Except String _))) := do
  let ⟨v,hview⟩ ← checked (view stage)
  let f := Format.mk true false
  let h := f.field stage f.header 0
  let payload := sourcePool ++ s.toUTF8.push 0
  let moved := (oldRows.map (movePool va (sourcePool.size+s.toUTF8.size+1))).push (29,sourcePool.size)
  let ⟨dyn,hd⟩ ← checked (v.section stage ".dynamic")
  let ⟨str,hs⟩ ← checked (v.section stage ".dynstr")
  let some ns := v.sections[v.names]? | throw "section names"
  let ⟨hn⟩ ← establish (v.sections[v.names]? = some ns)
  let ⟨di,he⟩ ← checked (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let ⟨⟨loadOK,idOK⟩⟩ ← establish (load < v.segments.size ∧ di < v.segments.size)
  let owner : Fin v.segments.size := ⟨load,loadOK⟩
  let id : Fin v.segments.size := ⟨di,idOK⟩
  let seg := fun i => v.format.field stage v.format.program (v.phBase i)
  let ⟨⟨srcRead,safe,ident,cls,ord,ver,fit,eh,ph,sh,before⟩⟩ ← establish
    (refStrings sourcePool oldRows = .ok refs ∧ StringTable.NoNullBytes s.toUTF8 ∧
     stage.extract 0 4 = Layout.magic ∧ stage[4]? = some 2 ∧ stage[5]? = some 1 ∧ stage[6]? = some 1 ∧
     off+payload.size ≤ stage.size ∧ f.header.size ≤ off ∧
     (∀ i : Fin (h .phnum), h .phoff+i.val*h .phentsize+f.program.size ≤ off) ∧
     (∀ i : Fin (h .shnum), off+payload.size ≤ h .shoff+i.val*h .shentsize) ∧
     v.pht.pos+v.segments.size*v.format.program.size ≤ off)
  let ⟨⟨pos,kind,lo,hi,origin,rest⟩⟩ ← establish
    (0 < payload.size ∧ seg owner .kind = 1 ∧ seg owner .address ≤ va ∧
     va+payload.size ≤ seg owner .address + min (seg owner .fileSize) (seg owner .memorySize) ∧
     seg owner .offset+va-seg owner .address = off ∧
     ∀ i : Fin v.segments.size, i ≠ owner → seg i .kind ≠ 1 ∨
        seg i .address+seg i .memorySize ≤ va ∨ va+payload.size ≤ seg i .address)
  let mapping : SoleMapping seg v.segments.size stage.size va ⟨off,payload.size⟩ owner :=
    ⟨pos,by simpa [Span.within] using fit,kind,lo,hi,origin,rest⟩
  let ⟨⟨table,offset,space,rows,tab,len,ni,na,dk,sk,link,extent⟩⟩ ← establish
    (v.backing stage (seg di .address) (seg di .fileSize) = .ok dyn.file ∧
     dyn.file.pos = seg di .offset ∧ (dyn.file.pos+dyn.file.len ≤ off ∨ off+payload.size ≤ dyn.file.pos) ∧
     v.format.rows stage dyn.file = .ok moved ∧ coordinate moved 5 = .ok va ∧ coordinate moved 10 = .ok payload.size ∧
     ns.file.pos+ns.file.len ≤ stage.size ∧ (ns.file.pos+ns.file.len ≤ off ∨ off+payload.size ≤ ns.file.pos) ∧
     dyn.kind = 6 ∧ str.kind = 3 ∧ v.sections[dyn.link]? = some str ∧ str.file = ⟨off,payload.size⟩)
  return ⟨fresh_strings_after_copy stage sourcePool off va s false oldRows refs v id owner dyn str ns
    srcRead safe hview ident cls ord ver fit eh (fun i hi => ph ⟨i,hi⟩) (fun i hi => sh ⟨i,hi⟩)
    before mapping he table offset space rows tab len hn ni na hd hs dk sk link extent⟩

/-- Replay the preceding nine scalar writes and the actual symbolic owner
    transport. The published comparison file is never used to stage a write. -/
private def witness (src actual : ByteArray) (s : String) : Except String String := do
  let v ← view src
  let f := v.format
  let pool ← v.section src ".dynstr"
  let dyn ← v.section src ".dynamic"
  let ds ← uniqueIndex v.sections (· == pool) "pool section"
  let rows ← f.rows src dyn.file
  let tab ← uniqueIndex rows (fun r => r.1 == 5) "DT_STRTAB"
  let len ← uniqueIndex rows (fun r => r.1 == 10) "DT_STRSZ"
  let owner ← uniqueIndex v.segments (fun seg =>
    seg.kind == 1 && seg.file.pos ≤ pool.file.pos && pool.file.pos+pool.file.len ≤ seg.file.pos+seg.file.len)
    "source pool file owner"
  let prog := f.field src f.program (v.phBase owner)
  let cut := prog .offset + prog .fileSize
  let off := Layout.roundUp cut (max 1 (f.field src f.sectionTable (v.shBase ds) .alignment))
  let va := prog .address + prog .fileSize + off - cut
  let payload := pool.file.bytes src ++ s.toUTF8.push 0
  let size := prog .fileSize + (off + payload.size - cut)
  let (advance,out) ← makeRoom v src src ⟨cut,off+payload.size-cut⟩ 4096
  need (advance == 0 && out == src) "source not a zero-advance placement"
  let mut staged := out
  for (slot,value) in [(Slot.offset,off),(.address,va),(.fileSize,payload.size)] do
    staged ← f.put staged f.sectionTable (v.shBase ds) slot value
  for slot in [Slot.fileSize,.memorySize] do
    staged ← f.put staged f.program (v.phBase owner) slot size
  let base := fun i => dyn.file.pos+i*f.dynamic.size
  for (i,slot,x) in [(tab,Slot.value,va),(len,.value,payload.size),
      (rows.size,.tag,29),(rows.size,.value,pool.file.len)] do
    staged ← f.put staged f.dynamic (base i) slot x
  let stage ← transportOwners v src staged #[⟨ds,pool,⟨off,payload.size⟩,va,payload⟩]
  let ⟨_interpretation⟩ ← certify stage (pool.file.bytes src) off va owner s rows (← v.dynamicStrings src)
  let result := copyPool payload stage off
  need (actual == result && (← insertPath src s.toUTF8 false none 4096 false) == result)
    "staged bytes differ from actual class writer or published file"
  let fresh ← view result
  let prior ← view stage
  need (fresh == prior) "freshly decoded records changed across payload copy"
  let freshPool ← fresh.section result ".dynstr"
  let freshDyn ← fresh.section result ".dynamic"
  need (fresh.sections[freshDyn.link]? == some freshPool && freshPool.file == ⟨off,payload.size⟩ &&
    freshPool.addr == va && (← fresh.backing result va payload.size) == freshPool.file)
    "fresh section link or LOAD owner differs"
  let expected := (← v.dynamicStrings src).push (29,s.toUTF8)
  need ((← fresh.dynamicStrings result) == expected && (← runtimeStrings fresh result) == expected)
    "fresh section/runtime references differ"
  let corrupt ← f.put result f.program (v.phBase owner) .fileSize (prog .fileSize)
  let broken ← view corrupt
  need ((← broken.dynamicStrings corrupt) == expected &&
    (runtimeStrings broken corrupt).isOk == false) "short LOAD mutation failed to distinguish consumers"
  return s!"LOAD={owner} section={ds} runtime=(VA {va}, size {payload.size}) file={off}; stage/PHT/links/dual reads agree, shortening LOAD breaks runtime only"

def main (args : List String) : IO Unit := do
  let [path, request, published] := args | throw <| IO.userError "usage: PoolStage ELF REQUEST PUBLISHED"
  IO.println (← IO.ofExcept (witness (← IO.FS.readBinFile path) (← IO.FS.readBinFile published) request))
