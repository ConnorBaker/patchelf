import RelocationRoles

namespace Patchelf.Elf.ClassView

theorem single_relative_sites {f : Format} {bs records : ByteArray} {ls : List LoadPages}
    (width : records.size = 8) (typ : f.read records 4 4 % 256 = 8)
    (site : f.read records 0 4 = a) (bound : a+4 ≤ 2^32)
    (o0 : initialOffset ls bs.size a = .ok b0) (o1 : initialOffset ls bs.size (a+1) = .ok b1)
    (o2 : initialOffset ls bs.size (a+2) = .ok b2) (o3 : initialOffset ls bs.size (a+3) = .ok b3) :
    relativeSites f (some ls) bs 17 records = .ok #[#[b0,b1,b2,b3]] := by
  have offsets : relativeOffsets f 17 records = #[a] := by
    unfold relativeOffsets
    simp only [beq_self_eq_true,ite_true,width]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rw [show List.range' [:8/8].start [:8/8].size [:8/8].step = [0] by decide,List.forIn_cons]
    simp [typ,site]
  unfold relativeSites
  rw [offsets]
  have fits : a ≤ 4294967292 := by omega
  rw [show Array.range 4 = [0,1,2,3].toArray by decide]
  simp [need,fits,o0,o1,o2,o3,Bind.bind,Except.bind,pure,Except.pure,Functor.map,Except.map]

private def coord (rows : Array (Nat × Nat)) (tag : Nat) : Except String (Option Nat) :=
  match rows.filter (·.1 == tag) with
  | #[] => pure none
  | #[(_,x)] => pure (some x)
  | _ => throw "ambiguous runtime relocation coordinate"

private theorem coord_none (h : rows.filter (·.1 == k) = #[]) : coord rows k = .ok none := by
  delta coord
  rw [h]
  rfl
private theorem coord_some (h : rows.filter (·.1 == k) = #[(k,x)]) : coord rows k = .ok (some x) := by
  delta coord
  rw [h]
  rfl

theorem View.one_rel (v : View) (bs : ByteArray) (ls : List LoadPages)
    (rows : Array (Nat × Nat)) (table site : Nat) (bytes : ByteArray) (b0 b1 b2 b3 : Option Nat)
    (obs : Format → Nat → RelocationTable → Array InitialWord → α)
    (word : v.format.word = 4)
    (r7 : rows.filter (·.1 == 7) = #[]) (r17 : rows.filter (·.1 == 17) = #[(17,table)])
    (r18 : rows.filter (·.1 == 18) = #[(18,8)]) (r19 : rows.filter (·.1 == 19) = #[(19,8)])
    (r23 : rows.filter (·.1 == 23) = #[]) (r36 : rows.filter (·.1 == 36) = #[])
    (count : rows.filter (·.1 == 0x6ffffffa) = #[(0x6ffffffa,1)])
    (dataRead : v.runtimeBytes (some ls) bs table 8 = .ok bytes)
    (width : bytes.size = 8) (typ : v.format.read bytes 4 4 % 256 = 8)
    (offset : v.format.read bytes 0 4 = site) (bound : site+4 ≤ 2^32)
    (o0 : initialOffset ls bs.size site = .ok b0) (o1 : initialOffset ls bs.size (site+1) = .ok b1)
    (o2 : initialOffset ls bs.size (site+2) = .ok b2) (o3 : initialOffset ls bs.size (site+3) = .ok b3) :
    let w : InitialWord := #[b0,b1,b2,b3]
    v.observeRelocationRows bs (some ls) rows obs =
      .ok #[obs v.format table ⟨17,17,some 8,some 1,bytes,#[w.read bs]⟩ #[w]] := by
  intro w
  have sites := single_relative_sites width typ offset bound o0 o1 o2 o3
  delta View.observeRelocationRows
  dsimp (config := {iota := false}) only
  have key (tag : Nat) :
      View.observeRelocationRows.match_1 (fun _ => Except String (Option Nat))
        (rows.filter (·.1 == tag)) (fun _ => pure none) (fun _ x => pure (some x))
        (fun _ => throw "ambiguous runtime relocation coordinate") = coord rows tag := rfl
  simp (config := {iota := false}) only [key]
  simp [List.forIn_cons,coord_none r7,coord_none r23,coord_none r36,
    coord_some r17,coord_some r18,coord_some r19,coord_some count,
    word,need,dataRead,sites,w,Bind.bind,Except.bind,pure,Except.pure]
end Patchelf.Elf.ClassView
