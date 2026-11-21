import DependencyRows
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion
namespace CacheRemoval
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000
private theorem forIn_congr {xs : List α} {b : β} {f g : α→β→Except String (ForInStep β)}
 (h : ∀ x∈xs, ∀ z, f x z=g x z) : forIn xs b f=forIn xs b g := by
 induction xs generalizing b with
 | nil => rfl
 | cons x xs ih =>
  simp only [List.forIn_cons,h x (by simp)]
  cases g x b with
  | error => rfl
  | ok v => cases v with
    | done => rfl
    | yield z => exact ih (fun u hu => h u (by simp [hu]))

theorem backing_congr (v : View) (size va n : Nat) (a b : Nat→Slot→Nat)
 (eq : ∀ i<v.segments.size,a i=b i) : v.backingWith size a va n=v.backingWith size b va n := by
 unfold View.backingWith
 apply congrArg (fun q : Except String (Array Span) => q >>= _)
 simp only [Std.Legacy.Range.forIn_eq_forIn_range']
 apply forIn_congr
 intro i hi acc
 have lt : i<v.segments.size := by simpa using hi
 rw [eq i lt]

theorem model_backing (p : Model) (g : p.Frame) (va n : Nat) :
 p.v.backing p.out va n = p.v.backingWith p.size p.ph va n := by
 unfold View.backing
 rw [placed_size _ _ g.install]
 exact backing_congr _ _ _ _ _ _ (fun i hi => p.program g i hi)

/-- The direct runtime observer is reopened from source-elected geometry and
    scalar assignments, preserving its original string pool. -/
def directRemoval (src : ByteArray) (ws : Words) (f : Format) (names : List ByteArray) :
 Except String {refs // runtimeStrings (model src ws f).v (emit src ws)=.ok (keptDynamicStrings names false refs)} := do
 let p := model src ws f
 let ⟨g⟩ ← p.enroll
 let ⟨machine⟩ ← demand ((p.h .machine == 3)=false) "direct removal requires non-i386"
 let ⟨i,index⟩ ← getRead (uniqueIndex p.v.segments (·.kind == 2) "runtime DYNAMIC")
 let ⟨bound⟩ ← demand (i<p.v.segments.size) "direct DYNAMIC index"
 let prog := p.ph i
 let ⟨table,area⟩ ← getRead (p.v.backingWith p.size p.ph (prog .address) (prog .fileSize))
 let ⟨offset⟩ ← demand (table.pos=prog .offset) "direct DYNAMIC origin"
 let ⟨old,oldRows⟩ ← getRead (f.rows src table)
 let ⟨oldAddr,_⟩ ← getRead (dynamicValue old 5 "runtime string-table coordinate" "missing tag")
 let ⟨oldLen,_⟩ ← getRead (dynamicValue old 10 "runtime string-table coordinate" "missing tag")
 let ⟨oldPool,_⟩ ← getRead (p.v.backingWith p.size p.ph oldAddr oldLen)
 let bytes := oldPool.bytes src
 let ⟨refs,original⟩ ← getRead (refStrings bytes old)
 let kept := old.filter (keepKey bytes names)
 let rows := kept.mapIdx (fun j r => (r.1,p.row f.dynamic (table.pos+j*f.dynamic.size) .value))
 let ⟨keys⟩ ← demand (enrolled rows=(enrolled old).filter (keepKey bytes names)) "direct retained indices"
 let ⟨decoded⟩ ← rowsAt p g table rows
 let ⟨addr,addrRead⟩ ← getRead (dynamicValue rows 5 "runtime string-table coordinate" "missing tag")
 let ⟨len,lenRead⟩ ← getRead (dynamicValue rows 10 "runtime string-table coordinate" "missing tag")
 let ⟨pool,poolRead⟩ ← getRead (p.v.backingWith p.size p.ph addr len)
 let ⟨samePool⟩ ← demand (pool=oldPool) "direct pool coordinate changed"
 let ⟨keep⟩ ← demand (Licensed src ws [pool]) "direct removal changes pool bytes"
 have parsed : f.rows (emit src ws) table=.ok rows := fixed_out ▸ decoded
 have backing (a n : Nat) : p.v.backing (emit src ws) a n=p.v.backingWith p.size p.ph a n := fixed_out ▸ model_backing p g a n
 have header : p.format.field p.out p.format.header 0=p.h := rowAt_eq p.src p.ws (f:=p.format) g.install g.header
 have no386 : p.v.i386Pages (emit src ws)=none := by
  rw [←show p.out=emit src ws from fixed_out]
  unfold View.i386Pages View.linuxI386
  change (do guard ((!p.format.wide && !p.format.msb && p.format.field p.out p.format.header 0 .machine == 3 && (p.out[7]? == some 0 || p.out[7]? == some 3))=true); _) = none
  rw [congrFun header .machine]
  simp [machine,Bool.and_false,Bool.false_and,guard,bind,Option.bind]
 have outRefs := refs_removed bytes names old rows refs original keys
 return ⟨refs,by
  unfold runtimeStrings
  rw [no386]
  simp only [bind,Except.bind]
  unfold View.directStringRole
  rw [index]
  simp only [bind,Except.bind]
  rw [show p.v.format.field (emit src ws) p.v.format.program (p.v.phBase i)=prog from fixed_out ▸ p.program g i bound]
  rw [backing,area]
  simp only [bind,Except.bind,offset,beq_self_eq_true,need,if_true,pure,Except.pure]
  have decodedV : p.v.format.rows (emit src ws) table=.ok rows := parsed
  rw [decodedV]
  simp only [bind,Except.bind]
  rw [addrRead,lenRead]
  simp only [bind,Except.bind]
  rw [backing,poolRead]
  simp only [bind,Except.bind]
  rw [emit_read keep (by simp),samePool]
  exact outRefs⟩
end CacheRemoval
