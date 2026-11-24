import Archived
open Editor Header Dynamic
open private Image Image.pool Image.active Image.dynamic require image nameIndex prependBody from Editor.Dynamic
namespace OriginalAdmission

theorem present {src site ss ps rows i keep page}
    (owner : prefixSite src = .ok (site,(ss,ps)))
    (words : wordsIn (format src) (site.entry.file.bytes src) = .ok rows)
    (existing : rows.findIdx? (·.1 == flags1) = some i) :
    noDefaultLib src keep page = Archived.noDefaultLib src keep page := by
  simp only [noDefaultLib,Archived.noDefaultLib,checkedWords,witness_ok owner,witness_ok words,bind,Except.bind,
    updateFlags,Archived.updateFlags,existing]

theorem spare {src site ss ps rows page}
    (owner : prefixSite src = .ok (site,(ss,ps)))
    (words : wordsIn (format src) (site.entry.file.bytes src) = .ok rows)
    (absent : rows.findIdx? (·.1 == flags1) = none)
    (room : (rows.length+1)*(2*(format src).width) ≤ site.entry.file.len) :
    noDefaultLib src false page = Archived.noDefaultLib src false page := by
  simp only [noDefaultLib,Archived.noDefaultLib,checkedWords,witness_ok owner,witness_ok words,bind,Except.bind,
    updateFlags,Archived.updateFlags,absent,firstNumeric,Archived.firstNumeric,Bool.false_or,
    decide_eq_false (Nat.not_lt_of_ge room),Bool.false_eq_true,↓reduceIte]

/-- Resident capacity in the actual pre-placement source keeps the entire old name action,
    including any error and all writes on success. -/
theorem names {v : Image} {src tag names page terminal rs pool}
    (indices : ((names : List ByteArray).mapM fun name => do return (tag,← nameIndex 0 name false)).run (Image.pool v) = .ok (rs,pool))
    (room : ((Image.active v).length+1+rs.length)*(2*(format src).width) ≤ (Image.dynamic v).file.len) :
    prependBody v src tag names page terminal false = Archived.prependBody v src tag names page terminal false := by
  simp only [prependBody,Archived.prependBody,Bool.false_and,indices]
  simp only [bind,Except.bind,
    Nat.sub_eq_zero_of_le room,Bool.false_or,show ((0:Nat) != 0) = false by decide,Bool.false_eq_true,↓reduceIte]
/-- Equality of public checked name results, carrying the same observable file and retained operands. -/
theorem published {v : Image} {src tag names page terminal rs pool}
    (source : image src = .ok v)
    (indices : ((names : List ByteArray).mapM fun name => do return (tag,← nameIndex 0 name false)).run (Image.pool v) = .ok (rs,pool))
    (room : ((Image.active v).length+1+rs.length)*(2*(format src).width) ≤ (Image.dynamic v).file.len) :
    prependChecked src tag names page terminal false = Archived.prependChecked src tag names page terminal false := by
  simp only [prependChecked,Archived.prependChecked,witness_ok source,bind,Except.bind]
  rw [OriginalAdmission.names indices room]
end OriginalAdmission
