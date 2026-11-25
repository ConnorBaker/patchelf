import Named
open Editor Header Dynamic
open private programFor require backing effectiveRead sourcePages from Editor.Dynamic
open private format_head from Named

namespace JointFile
/-- The independently elected DYNAMIC site must have readable, file-backed active rows. -/
def wordsAt (v : View) : Except String (List WordRow) := do
  let st ← Section.rows v false
  let ns := (← Section.stringTable (v.read 0 64) st.2).file
  let d ← Section.Scope.lookup (st.2,v.area ns) ".dynamic".toUTF8
  let (_,ps) ← Section.rows v true
  let p ← programFor ps d
  require (false || p.isSome) "requires one PT_DYNAMIC"
  require (d.kind == 6 && p.all fun owner => owner.file.len ≤ owner.extent) "named and runtime DYNAMIC differ"
  let _ ← backing ps d
  require (effectiveRead ps (sourcePages ps none) d.file.pos d.va d.file.len) "unmapped DYNAMIC prefix"
  wordsIn (format (v.read 0 64)) (v.area d.file)

/-- ELF64 little-endian main programs with a writable PT_DYNAMIC. Read the address of the
    last debugger operand using the elected table and writable backing in every admitted page world. -/
def debuggerSlot (v : View) : Option Nat := do
  let f := format (v.read 0 64)
  guard (f.wide && !f.big && (f.read (v.read 0 64) 16 2).toOption == some 2 &&
    (f.read (v.read 0 64) 18 2).toOption == some 183)
  let (_,ps) ← (Section.rows v true).toOption
  let [pd] := ps.toList.filter (·.kind == 2) | none
  let words ← (wordsAt v).toOption
  let (_,i) ← words.zipIdx.findRev? (fun (r,_) => r.1 == 21)
  let offset := 16*i+8
  let worlds := pageSizes.filter (compatible ps)
  guard (pd.info &&& 2 != 0 && worlds.contains 4096 && worlds.all fun q =>
    filePagesWith ps q (fun flags => flags &&& 6 == 6) (pd.file.pos+offset) (pd.va+offset) 8)
  return pd.va+offset

theorem words_source (b : ByteArray) : wordsAt (.source b) = prefixWords b := by
  simp [wordsAt,prefixWords,prefixSite,Section.site,View.source,View.area,Area.bytes,format_head b,bind_assoc]
end JointFile
