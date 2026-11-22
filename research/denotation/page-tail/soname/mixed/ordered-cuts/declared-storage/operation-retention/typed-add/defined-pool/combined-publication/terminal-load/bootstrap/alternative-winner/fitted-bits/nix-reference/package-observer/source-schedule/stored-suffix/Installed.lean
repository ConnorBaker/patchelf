import Planner
import Read
open Patchelf Elf ClassView StoredNeeded SourceWindow StoredSuffix

structure Evidence (src text key : ByteArray) (va : Nat) where
  out : ByteArray
  cursor : Fin src.size
  old : Nat
  selected : Nat
  roles : PathNameSource
  areas : List (PathNameRole × Span)
  original : pathNameSource src = .ok (some roles)
  backings : MappedPathSet.pools src roles = .ok areas
  reached : choose src text key cursor 191 = .ok (some out)
  offered : proposal src text key va 191 = .ok (some out)
  retained : ∀ a ∈ areas, a.1.pool = a.2.bytes src ∧
    (StringTable.mk (a.2.bytes out)).lookup selected = some text

private def foundByte (o : Option UInt8) : Except String ((b : UInt8) ×' PLift (o = some b)) :=
  match o with
  | none => .error "hash conflict"
  | some b => .ok ⟨b,⟨rfl⟩⟩

private theorem chosen (hr : pathNameSource src = .ok (some roles))
    (hp : MappedPathSet.prepare src roles 29 true text.isEmpty = .ok p)
    (hs : PathIndex.Resources p.format src text p.sites (fun _ => true) picked p.fixed p.reads)
    (cursor : Fin src.size) (b : UInt8) :
    let ws := PathIndex.words p.format picked ++ p.fixed
    let f := emit src ws
    let j : Fin f.size := ⟨cursor,by simp [f]⟩
    preferred f key j src[cursor] 191 = some b →
    choose src text key cursor 191 = .ok (some (emit src ((⟨cursor.val,1⟩,⟨#[b]⟩)::ws))) := by
  intro ws f j pick
  rw [fromResources hr hp hs cursor 191 key, set_emit src ws cursor b j.isLt]
  change Except.ok ((preferred f key j src[cursor] 191).map _) = _
  rw [pick]; rfl

private theorem atOrigin (large : va ≥ 31) (original : mapped src = .ok (v,layers))
    (origin : v.runtimeOrigin (some layers) src (va-31) 63 = .ok o)
    (inside : o.pos+31 < src.size) (reach : choose src text key ⟨o.pos+31,inside⟩ 191 = .ok (some out)) :
    proposal src text key va 191 = .ok (some out) := by
  simp [proposal,large,original,origin,need,inside,Bind.bind,Except.bind,Pure.pure,Except.pure,reach]

def witness (src key text : ByteArray) (va : Nat) : Except String (Evidence src text key va) := do
  let ⟨some roles,hr⟩ ← marked (pathNameSource src) | throw "source roles"
  let ⟨p,hp⟩ ← marked (MappedPathSet.prepare src roles 29 true text.isEmpty)
  let some head := p.sites[0]? | throw "no original slot"
  let old := head.old
  let some longer := head.pool.lookup old | throw "unreadable original slot"
  let lead := longer.extract 0 (longer.size - text.size)
  let i := old+lead.size
  let ⟨hs⟩ ← resources p src text lead old
  let ws := PathIndex.words p.format (p.sites.toList.map (fun s => (s,i))) ++ p.fixed
  let f := emit src ws
  let ⟨vaOk⟩ ← check (va ≥ 31)
  let ⟨(v,ls),hm⟩ ← marked (mapped src)
  let ⟨o,ho⟩ ← marked (v.runtimeOrigin (some ls) src (va-31) 63)
  let pos := o.pos+31
  if h : pos < src.size then
    let cursor : Fin src.size := ⟨pos,h⟩
    let j : Fin f.size := ⟨cursor,by simpa only [f,emit_size] using cursor.isLt⟩
    let ⟨clean⟩ ← check (visible text = text)
    let result ← foundByte (preferred f key j (getElem src cursor.val cursor.isLt) 191)
    let b := result.fst
    have pick := result.snd.down
    let all : Words := (⟨pos,1⟩,⟨#[b]⟩)::ws
    let ⟨areas,backings⟩ ← marked (MappedPathSet.pools src roles)
    let ⟨kept⟩ ← check (∀ a ∈ areas, a.1.pool = a.2.bytes src ∧
      (StringTable.mk (a.2.bytes src)).lookup old = some (lead++text) ∧
      Licensed src all [⟨a.2.pos+i,text.size+1⟩])
    have reached := chosen hr hp hs cursor b pick
    return ⟨emit src all,cursor,old,i,roles,areas,hr,backings,reached,
      atOrigin vaOk hm ho h reached,by
      intro a member
      obtain ⟨same,before,license⟩ := kept a member
      exact ⟨same,(after a.2 all before license).trans (congrArg some clean)⟩⟩
  throw "bad source cursor"

def main (args : List String) : IO Unit := do
  let [src,registered] := args | throw (IO.userError "expected registered old and new")
  let key := "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3".toUTF8
  let text := "$ORIGIN/new".toUTF8
  let result ← IO.ofExcept (witness (← IO.FS.readBinFile src) key text 330925)
  unless result.out == (← IO.FS.readBinFile registered) do throw (IO.userError "full registered file differs")
  let some fresh ← IO.ofExcept (pathNameSource result.out) | throw (IO.userError "missing fresh roles")
  let areas ← IO.ofExcept (MappedPathSet.pools result.out fresh)
  unless areas.length == 11 && areas.all (fun (r,span) => r.rows.contains (29,result.selected) &&
      (StringTable.mk (span.bytes result.out)).lookup result.selected == some text) do
    throw (IO.userError "fresh role observation differs")
  IO.println s!"old={result.old} lead={result.selected-result.old} selected={result.selected} cell={result.cursor.val} sourcePoolReadings={result.areas.length} bytes={result.out.size}"
