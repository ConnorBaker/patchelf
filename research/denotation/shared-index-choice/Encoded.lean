import Patchelf.CLI.Flags

open Patchelf Elf CLI ClassView StoredNeeded

private def checked (label : String) (b : Bool) : IO Unit :=
  if b then IO.println label else throw (IO.userError label)

private def pool (indices : List Nat) := StringTable.mk <| indices.foldl
  (fun (b : ByteArray) i => (b.set! i 90).set! (i+1) 0)
  ⟨Array.replicate 336 81⟩

private def src : ByteArray := ⟨#[1,0,0,0,72,0,0,0,1,0,0,0,0,0,0,0]⟩
private def fmt : Format := ⟨false,false⟩
private def cell : Span := ⟨4,4⟩
private def low : List Span := [⟨4,1⟩]
private def text := "Z".toUTF8
private def site (sp : Span) (codes : List Nat) (old : Nat := 72) : PathIndex :=
  ⟨sp,pool codes,old,none⟩

private def path (codes : List Nat) (frame : List Span) :=
  let sites := #[site cell codes,site cell [73,328]]
  assignPathIndices fmt src text sites cell 72 (fun _ => true) (frame := frame)

private def needed (codes : List Nat) (frame : List Span) :=
  NeededIndex.realize src fmt [.inr (0,codes),.inr (0,[73,328])] frame

private def code (b : ByteArray) := fmt.read b cell.pos cell.len

def main : IO Unit := do
  for (label,codes,holds,want) in
      [("first",[73,328],[],some 73),("disjoint",[17],[],none),
       ("equal",[73],[],some 73),("partial byte first",[73,328],low,none),
       ("partial byte later",[328],low,some 328),("full old cell",[73,328],[cell],none)] do
    let p := ((path codes holds).toOption.join).map (code ·.1)
    let n := (needed codes holds).toOption.map code
    checked label (p == want && n == want)
  let codes := [73,328]
  let licensed (n : Nat) := decide (Licensed src [(cell,encode fmt cell.len n)] low)
  let selected := (72 :: codes).find? (fun n => codes.contains n && licensed n)
  checked "encoding intersection" (selected == some 328)
  let independent := NeededIndex.realize src fmt [.inr (0,[73]),.inr (8,[328])] []
  checked "independent fields" (independent.toOption.any fun b =>
    fmt.read b 4 4 == 73 && fmt.read b 12 4 == 328)
  let fieldA : Span := ⟨4,2⟩
  let fieldB : Span := ⟨5,2⟩
  let overlap := fun (codes : List Nat) => do
    let ss := #[site fieldA codes 72,site fieldB [1] 0]
    let some (out,_) ← assignPathIndices fmt src text ss fieldA 72 (fun _ => true) | return false
    return fmt.read out 4 2 == 257 && fmt.read out 5 2 == 1
  checked "coupled path fields: local first conflicts" ((overlap [1,257]).isOk == false)
  checked "coupled path fields: second agrees" ((overlap [257]).toOption == some true)
  let across := fun (codes : List Nat) =>
    NeededIndex.realize src fmt [.inr (0,codes),.inr (4,[22])] []
  checked "coupled dependency rows: local first conflicts" ((across [2,1]).isOk == false)
  checked "coupled dependency rows: second agrees" ((across [1]).toOption.any
    fun b => fmt.read b 4 4 == 1 && fmt.read b 8 4 == 22)
  let allowed := #[site cell [73,328],site cell [73,328]]
  checked "enumeration order is supplied by the first role"
    (PathIndex.choose allowed text (site cell [73,328]) == some 73 &&
     NeededIndex.choose [328,73] [[73,328]] 72 false == some 328)
  let held := #[site cell [73,328] 328,site cell [73,328] 328]
  checked "both preserve an admissible incumbent"
    (PathIndex.choose held text (site cell [73,328] 328) == some 328 &&
     NeededIndex.choose [73,328] [[73,328]] 328 false == some 328)
  let present := site cell [73]
  let missing := site ⟨8,4⟩ []
  let ss := #[present,missing]
  let prep := PathIndex.prepare ss text (fun _ => false) #[]
  let early := match prep [present,missing] with
    | .error "path index overlaps retained data" => true | _ => false
  let absent := match prep [missing,present] with | .ok none => true | _ => false
  checked "path role order preserves error vs absent" (early && absent)
  let badRead : List Span := [⟨17,0⟩]
  let failAt := fun (codes : List Nat) => match NeededIndex.realize src fmt [.inr (0,codes)] badRead with
    | .error e => e | .ok _ => ""
  checked "dependency intersection fails before write rights"
    (failAt [] == "no common dependency index" && failAt [73] != "" &&
      failAt [73] != "no common dependency index")
