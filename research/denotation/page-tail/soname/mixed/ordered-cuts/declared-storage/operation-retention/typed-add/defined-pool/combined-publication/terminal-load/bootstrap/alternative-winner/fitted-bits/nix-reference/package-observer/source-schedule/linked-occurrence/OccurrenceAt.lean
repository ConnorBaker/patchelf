import LinkedOccurrence
open Patchelf Elf ClassView
namespace SourceWindow.LinkedName

private theorem element {f : α → Except String β} {xs : List α} {ys : List β} {n : Nat}
    (mapped : xs.mapM f = .ok ys) (member : xs[n]? = some x) :
    ∃ y, f x = .ok y ∧ ys[n]? = some y := by
  induction xs generalizing ys n with
  | nil => simp at member
  | cons a as ih =>
    rw [List.mapM_cons] at mapped
    cases e : f a with
    | error why => simp [e,bind,Except.bind] at mapped
    | ok b =>
      cases k : as.mapM f with
      | error why => simp [e,k,bind,Except.bind] at mapped
      | ok bs =>
        have eq : b::bs=ys := by simpa [e,k,bind,Except.bind,pure,Except.pure] using mapped
        subst ys
        cases n with
        | zero => simp at member; subst x; exact ⟨b,e,rfl⟩
        | succ n => simpa using ih (ys:=bs) (n:=n) k (by simpa using member)

/-- The enrolled ordinal agrees with the element of the product's complete symbol reader
    whenever that reader succeeds. Other invalid entries can prevent the table read. -/
theorem table_element (f : Format) (table pool : ByteArray) (ok : StoredRunpath.names f table pool = .ok ns)
    (row : Nat) (inside : row < table.size/f.symbol.size) :
    ns[row]? = some (if f.field table f.symbol (row*f.symbol.size) .name = 0 then none
      else (StringTable.mk pool).lookup (f.field table f.symbol (row*f.symbol.size) .name)) := by
  unfold StoredRunpath.names at ok
  rw [Array.mapM_eq_mapM_toList] at ok
  
  let elemAt : Nat → Except String (Option ByteArray) := fun (i : Nat) => do
    let n := f.field table f.symbol (i*f.symbol.size) .name
    if n == 0 then return none
    let some text := (StringTable.mk pool).lookup n | throw "invalid dynamic symbol name"
    return some text
  change List.toArray <$> ((Array.range (table.size/f.symbol.size)).toList.mapM elemAt) = Except.ok ns at ok
  generalize hk : (Array.range (table.size/f.symbol.size)).toList.mapM elemAt = result at ok
  cases result with
  | error why => contradiction
  | ok values =>
    have eq : values.toArray=ns := Except.ok.inj ok
    subst ns
    obtain ⟨y,elem,atRow⟩ := element hk (n:=row) (x:=row) (by simp [getElem?_pos,inside])
    rw [List.getElem?_toArray,atRow]
    by_cases empty : f.field table f.symbol (row*f.symbol.size) .name = 0
    · simp [elemAt,empty] at elem ⊢; exact (Except.ok.inj elem).symm
    · cases l : (StringTable.mk pool).lookup (f.field table f.symbol (row*f.symbol.size) .name) <;>
        simp [elemAt,empty,l] at elem ⊢ <;> exact (Except.ok.inj elem).symm

/-- The fresh linked observation is exactly the selected product row of this DYNSYM. -/
theorem corresponding (parsed : view file = .ok v) (table : v.sections[tabOrd]? = some tab)
    (kind : tab.kind=11) (link : v.sections[tab.link]? = some strings)
    (fit : tab.file.pos+tab.file.len ≤ file.size) (inside : row < tab.file.len/v.format.symbol.size)
    (found : StoredRunpath.names v.format (tab.file.bytes file) (strings.file.bytes file) = .ok ns) :
    ns[row]? = some (read tabOrd row file) := by
  have size : (tab.file.bytes file).size=tab.file.len := by simp [Span.bytes,ByteArray.size_extract]; omega
  have en := table_element _ _ _ found row (by simpa only [size] using inside)
  let at_ := row*v.format.symbol.size
  have contained := v.format.symbol.locate_bounds at_ .name
  have bound := (Nat.le_div_iff_mul_le (by
    cases h : v.format.wide <;> simp [Format.symbol,h,Schema.size] <;> omega)).mp (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at bound
  have word : v.format.field (tab.file.bytes file) v.format.symbol at_ .name =
      v.format.field file v.format.symbol (tab.file.pos+at_) .name := by
    unfold Format.field
    rw [Schema.locate_offset _ _ (tab.file.pos+at_),Schema.locate_offset _ _ at_]
    rw [tab.file.read_bytes file fit v.format _ _ (by
      rw [Schema.locate_offset] at contained
      change row*v.format.symbol.size+(v.format.symbol.locate .name 0).pos+(v.format.symbol.locate .name 0).len ≤ _
      have c : at_+(v.format.symbol.locate .name 0).pos+(v.format.symbol.locate .name 0).len ≤ at_+v.format.symbol.size := contained.2
      dsimp only [at_] at c; omega)]
    simp only [Nat.add_assoc]
  change (v.format.field _ _ at_ _) = _ at word
  have clean := en
  change _ = some (if v.format.field _ _ at_ _ = 0 then _ else _) at clean
  rw [word] at clean
  rw [clean]
  have l : layout v tabOrd row = some (v.format.symbol.locate .name (tab.file.pos+at_),strings.file) := by
    simp [layout,table,kind,link,inside,guard,at_]
  by_cases zero : v.format.field file v.format.symbol (tab.file.pos+at_) .name=0 <;>
    simp only [Format.field] at zero <;>
    simp [read,parsed,Except.toOption,l,atIndex,Format.field,zero,guard,failure,Alternative.failure]

end SourceWindow.LinkedName
#print axioms SourceWindow.LinkedName.table_element
