import Snapshot
open Editor Dynamic
open private Image prependBody from Editor.Dynamic
open private Previous.prependBody from Snapshot
namespace CheckedSelection

theorem rowObservation (b : ByteArray) : prefixWords b = Previous.prefixWords b := rfl

theorem wordEdit (b : ByteArray) (wanted : List WordRow → List WordRow) (write : NumericWriter) :
    checkedWords b wanted write = Previous.checkedWords b wanted write := rfl

theorem flags (b : ByteArray) (keep : Bool) (page : Option Nat) :
    noDefaultLib b keep page = Previous.noDefaultLib b keep page := rfl

theorem debug (b : ByteArray) (keep : Bool) (page : Option Nat) :
    addDebug b keep page = Previous.addDebug b keep page := rfl

theorem names (v : Image) (b : ByteArray) tag names page terminal keep :
    prependBody v b tag names page terminal keep = Previous.prependBody v b tag names page terminal keep := by
  simp only [prependBody,Previous.prependBody,wordsFrom,bind_assoc,pure_bind,insertRows,Bool.not_or,bne]
  rfl

theorem checkedNames (b : ByteArray) tag ns page terminal keep :
    prependChecked b tag ns page terminal keep = Previous.prependChecked b tag ns page terminal keep := by
  simp only [prependChecked,Previous.prependChecked,names]

theorem addNames (b : ByteArray) tag ns page terminal :
    prependNames b tag ns page terminal = Previous.prependNames b tag ns page terminal := by
  simp only [prependNames,Previous.prependNames,checkedNames]

theorem firstName (b : ByteArray) tag name page :
    insertName b tag name page = Previous.insertName b tag name page := by
  simp only [insertName,Previous.insertName,insertNameChecked,Previous.insertNameChecked,checkedNames]
  rfl

theorem keptName (b : ByteArray) tag name page :
    insertKept b tag name page = Previous.insertKept b tag name page := by
  simp only [insertKept,Previous.insertKept,insertKeptChecked,Previous.insertKeptChecked,checkedNames]

end CheckedSelection

#print axioms CheckedSelection.flags
#print axioms CheckedSelection.debug
#print axioms CheckedSelection.addNames
#print axioms CheckedSelection.firstName
#print axioms CheckedSelection.keptName
