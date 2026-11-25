import Editor.Dynamic
open Editor Dynamic
namespace PrefixRead

/-- Once the active FLAGS_1 cell is elected, only its successors can shadow it. -/
theorem effectiveFlag {out : ByteArray} (before after : List WordRow) (value : Nat)
    (cells : prefixWords out = .ok (before ++ (flags1,value)::after))
    (last : ∀ r ∈ after, r.1 ≠ flags1) :
    (prefixWords out).map (fun rows => (rows.findRev? (·.1 == flags1)).any
      (fun r => r.2 &&& nodeflib != 0)) = .ok (value &&& nodeflib != 0) := by
  have stop : after.reverse.find? (·.1 == flags1) = none := by simpa using last
  simp [cells,Except.map,List.find?_append,stop,List.append_assoc]

/-- The three actual row orders of jointPathFlags all elect its requested bit. -/
theorem jointEffective {out : ByteArray} {tag index : Nat} (old : List WordRow)
    (absent : ∀ r ∈ old, r.1 ≠ flags1) (path : tag ≠ flags1)
    (cells : prefixWords out = .ok (old.dropLast ++ [(tag,index),(flags1,nodeflib)] ++ old.getLast?.toList) ∨
      prefixWords out = .ok ([(tag,index),(flags1,nodeflib)] ++ old) ∨
      prefixWords out = .ok ([(flags1,nodeflib),(tag,index)] ++ old)) :
    (prefixWords out).map (fun rows => (rows.findRev? (·.1 == flags1)).any
      (fun r => r.2 &&& nodeflib != 0)) = .ok true := by
  rcases cells with terminal | first | second
  · apply effectiveFlag (old.dropLast ++ [(tag,index)]) old.getLast?.toList nodeflib
    · simpa only [List.append_assoc,List.cons_append,List.nil_append] using terminal
    · intro r h; exact absent r (List.mem_of_getLast? (Option.mem_toList.mp h))
  · exact effectiveFlag [(tag,index)] old nodeflib first absent
  · apply effectiveFlag [] ((tag,index)::old) nodeflib second
    intro r h; rcases List.mem_cons.mp h with rfl | h
    · exact path
    · exact absent r h

private def reads (rs : List WordRow) :=
  (rs.findRev? (·.1 == flags1)).any (fun r => r.2 &&& nodeflib != 0)

#guard reads [(1,0),(1,0),(flags1,nodeflib),(0,42)]
#guard reads [(flags1,0),(29,7),(flags1,nodeflib),(0,42)]
#guard !reads [(flags1,nodeflib),(29,7),(flags1,0),(0,42)]
end PrefixRead
