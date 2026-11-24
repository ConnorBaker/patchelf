import Std
import Editor.StringPool

namespace StringIndex

/-- If a 13-byte and a 10-byte terminated spelling disagree where they would
    overlap, retaining their low two index bytes forces this much mapped pool. -/
theorem poolSize (pool : ByteArray) (needed soname : Nat)
    (lowNeeded : needed % 65536 = 377) (lowSoname : soname % 65536 = 387)
    (fitsNeeded : needed + 13 ≤ pool.size) (fitsSoname : soname + 10 ≤ pool.size)
    (neededByte : pool[needed + 10]? = some 115) (sonameByte : pool[soname]? = some 99) :
    65926 ≤ pool.size := by
  have clash : needed + 10 ≠ soname := by
    intro eq
    rw [eq, sonameByte] at neededByte
    cases neededByte
  omega

private theorem stopBounds (a : ByteArray) (i stop : Nat)
    (found : a.findIdx? (· == 0) i = some stop) : i ≤ stop ∧ stop < a.size := by
  change ByteArray.findIdx?.loop a (· == 0) i = _ at found
  fun_induction ByteArray.findIdx?.loop with
  | case1 j room test => cases found; exact ⟨by omega,room⟩
  | case2 j room test ih => have := ih found; omega
  | case3 j room => cases found

private theorem located {pool : ByteArray} {i k : Nat} {n : ByteArray}
    (look : Editor.StringPool.lookup pool i = .ok n) (lt : k < n.size) :
    i+n.size+1 ≤ pool.size ∧ pool[i+k]? = n[k]? := by
  unfold Editor.StringPool.lookup at look
  cases h : pool.findIdx? (· == 0) i with
  | none => rw [h] at look; cases look
  | some stop =>
    rw [h] at look
    cases look
    have ⟨a,b⟩ := stopBounds pool i stop h
    have inPool := ByteArray.getElem_extract_aux lt
    constructor
    · rw [ByteArray.size_extract]; omega
    · simp only [getElem?_pos, inPool, lt, ByteArray.getElem_extract]

theorem lookupBound (pool : ByteArray) (n s : Nat)
    (lowNeeded : n % 65536 = 377) (lowSoname : s % 65536 = 387)
    (dep : Editor.StringPool.lookup pool n = .ok "libanswer.so".toUTF8)
    (soname : Editor.StringPool.lookup pool s = .ok "client.so".toUTF8) :
    65926 ≤ pool.size := by
  have ⟨extentN,byteN⟩ := located dep (k := 10) (by decide)
  have ⟨extentS,byteS⟩ := located soname (k := 0) (by decide)
  change pool[s+0]? = some 99 at byteS
  exact poolSize pool n s lowNeeded lowSoname extentN extentS byteN (by simpa using byteS)

#print axioms lookupBound
end StringIndex
