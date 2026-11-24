import Editor.TerminalRow
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private middle write_middle from Editor.DynamicPrefixProof
namespace Editor.Dynamic
theorem addDebug_spare (pre active spare rest post : ByteArray) (slots : Nat) (s : Section.Site) (t : Section.Table)
    (old : List WordRow)
    (src : ByteArray) (file : src = pre++(active++spare)++(rest++post))
    (source : wordsIn (format src) active = .ok old)
    (size : active.size = old.length*(2*(format src).width)) (vacancy : spare.size = 2*(format src).width)
    (whole : rest.size = slots*(2*(format src).width)) (area : s.entry.file = ⟨pre.size,(active++spare++rest).size⟩)
    (named : Section.site src ".dynamic".toUTF8 = .ok s) (site : prefixSite src = .ok (s,t))
    (apart : s.names.stop ≤ pre.size ∨ pre.size+(active++spare).size ≤ s.names.pos)
    (free : directoryFree src pre.size (active++spare).size)
    (permission : prefixPermission src t.2 s.table.2 s.entry old [(21,0)] (prefixPayload src s.entry old [(21,0)]) = .ok ())
    (absent : old.any (fun r => r.1 == 21) = false) :
    let out := pre ++ prefixBytes (format src) [(21,0)] active ++ (rest++post)
    prefixWords src = .ok old ∧ addDebug src = .ok out ∧ prefixWords out = .ok ((21,0)::old) := by
  let f := format src
  have whole' : (.empty++active++spare++rest : ByteArray).size = (old.length+slots+1)*(2*f.width) := by
    simp [f,ByteArray.size_append,size,vacancy,whole,Nat.succ_mul,Nat.add_mul]; omega
  let q : SourceCut src := ⟨pre,.empty,active,spare,rest,post,s,t,[],old,old.length+slots+1,
    by simpa using file,by simp,size,vacancy,by simpa using whole',by simp,
    by simpa using area,named,site,by simpa using apart,by simpa using free,by simp,by simp,source⟩
  obtain ⟨oldRead,newRead,_⟩ := q.insert (21,0) (by decide)
    (Nat.lt_of_lt_of_le (by decide : 21 < 2^32) (word_bound _)) (by have := word_bound (format src);omega)
  have done := q.debug rfl absent permission
  exact ⟨by simpa [q] using oldRead,by simpa [SourceCut.output,q] using done.1,
    by simpa [SourceCut.output,q] using done.2⟩
end Editor.Dynamic

namespace TerminalRow
theorem insert (pre left slot spare tail post : ByteArray) (s : Section.Site) (t : Section.Table)
    (xs : List WordRow) (term n index : Nat) (src : ByteArray)
    (file : src = (pre++left)++(slot++spare)++(tail++post)) (f : Format) (fmt : format src = f)
    (start : left.size = xs.length*(2*f.width)) (width : slot.size = 2*f.width) (space : spare.size = slot.size)
    (whole : (left++slot++spare++tail).size = n*(2*f.width)) (room : xs.length+1 < n)
    (area : s.entry.file = ⟨pre.size,(left++slot++spare++tail).size⟩)
    (named : Section.site src ".dynamic".toUTF8 = .ok s) (site : prefixSite src = .ok (s,t))
    (apart : s.names.stop ≤ (pre++left).size ∨ (pre++left).size+(slot++spare).size ≤ s.names.pos)
    (free : directoryFree src (pre++left).size (slot++spare).size)
    (fits : index < 256^f.width) (active : ∀ r ∈ xs, r.1 ≠ 0)
    (cells : ∀ j (hj : j < xs.length), cellAt f left j = .ok xs[j]) (stop : cellAt f slot 0 = .ok (0,term))
    (tag : Nat := 29) (live : tag ≠ 0 := by decide) (fitsTag : tag < 256^f.width := by exact Nat.lt_of_lt_of_le (by decide) (word_bound _)) :
    prefixWords src = .ok (xs++[(0,term)]) ∧
    prefixWords (write src (pre++left).size index tag) = .ok (xs++[(tag,index),(0,term)]) ∧
    ∀ worlds, prefixPermission src t.2 s.table.2 s.entry (xs++[(0,term)]) [(tag,index)]
      (prefixPayload src s.entry (xs++[(0,term)]) [(tag,index)] xs.length) worlds xs.length = .ok () →
      insertPrefix src t.2 s.table.2 s.entry (xs++[(0,term)]) [(tag,index)] worlds xs.length =
        .ok (write src (pre++left).size index tag) := by
  subst f
  have stopped : wordsIn (format src) slot = .ok [(0,term)] := by
    rw [words_of_scan _ _ 1 (by simpa using width),scanWords,stop]; rfl
  let q : SourceCut src := ⟨pre,left,slot,spare,tail,post,s,t,xs,[(0,term)],n,file,start,by simpa using width,
    space.trans width,whole,by simp;omega,area,named,site,apart,free,active,cells,stopped⟩
  obtain ⟨original,fresh,writes⟩ := q.insert (tag,index) live fitsTag fits
  let raw := prefixBytes (format src) [(tag,index)] slot
  have length : raw.size = (slot++spare).size := by simp [raw,prefixBytes,encode_size,space,width];omega
  have atFile : src.extract (pre++left).size ((pre++left).size+2*(format src).width) = slot := by
    rw [←width,file]
    simpa only [ByteArray.append_assoc] using middle (pre++left) slot (spare++(tail++post))
  have output : write src (pre++left).size index tag = q.output (tag,index) := by
    simpa only [write,atFile,←file,SourceCut.output,q,raw] using write_middle (pre++left) (slot++spare) raw (tail++post) length
  exact ⟨original,output ▸ fresh,fun worlds yes => output ▸ writes worlds yes⟩
end TerminalRow
