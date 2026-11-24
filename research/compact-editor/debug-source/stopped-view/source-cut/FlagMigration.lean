import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private middle from Editor.DynamicPrefixProof
namespace Historical
structure ExistingFlag (src : ByteArray) where
    (head left tag was tail post : ByteArray) (s : Section.Site)
    (t : Section.Table) (xs : List WordRow) (terminal n i : Nat) (inside : i < xs.length)
    (f : Format) (fmt : format src = f)
    (file : src = head++((left++tag)++was++tail)++post)
    (start : left.size = i*(2*f.width)) (tagSize : tag.size = f.width) (wasSize : was.size = f.width)
    (whole : ((left++tag)++was++tail).size = n*(2*f.width)) (room : xs.length < n)
    (area : s.entry.file = ⟨head.size,((left++tag)++was++tail).size⟩)
    (named : Section.site src ".dynamic".toUTF8 = .ok s) (site : prefixSite src = .ok (s,t))
    (apart : s.names.stop ≤ head.size ∨ head.size+((left++tag)++was++tail).size ≤ s.names.pos)
    (free : directoryFree src head.size ((left++tag)++was++tail).size)
    (active : ∀ r ∈ xs, r.1 ≠ 0)
    (cells : ∀ (j : Nat) (hj : j < xs.length), cellAt f ((left++tag)++was++tail) j = .ok xs[j])
    (stop : cellAt f ((left++tag)++was++tail) xs.length = .ok (0,terminal))
    (index : (xs++[(0,terminal)]).findIdx? (fun (r : WordRow) => r.1 == flags1) = some i)
    (effective : ((flagWords (xs++[(0,terminal)])).findRev? (·.1 == flags1)).any
      (fun r => r.2 &&& nodeflib != 0) = true)
    (changed : xs[i].2 ||| nodeflib ≠ xs[i].2)
    (permission : flagPermission src t.2 s.table.2 s.entry (xs++[(0,terminal)]) i (xs[i].2 ||| nodeflib) = .ok ())
    (wire : cellAt f (tag++f.encode (xs[i].2 ||| nodeflib) f.width) 0 = .ok (xs[i].1,xs[i].2 ||| nodeflib))

def ExistingFlag.output (q : ExistingFlag src) := emit src [flagWrite q.f q.s.entry q.i
  ((q.xs[q.i]'q.inside).2 ||| nodeflib)]

/-- Previous public source facts select exactly the same file write. -/
def ExistingFlag.focus (q : ExistingFlag src) : Editor.Dynamic.ExistingFlag src := by
  rcases q with ⟨head,left,tag,was,tail,post,s,t,xs,terminal,n,i,inside,f,fmt,file,start,
    tagSize,wasSize,whole,room,area,named,site,apart,free,active,cells,stop,index,effective,changed,permission,wire⟩
  let table := left++tag++was++tail
  have original : s.entry.file.bytes src = table := by rw [area,file]; exact middle _ _ _
  have htag : table.extract (i*(2*f.width)) (i*(2*f.width)+f.width) = tag := by
    rw [← start,← tagSize]
    simpa only [table,ByteArray.append_assoc] using middle left tag (was++tail)
  exact ⟨s,t,xs,terminal,n,i,inside,f,fmt,by simp [area,Area.stop,file,ByteArray.size_append],
    by simpa [area] using whole,room,named,site,by simpa only [area,Area.stop] using apart,
    by simpa only [area] using free,active,by rwa [original],by rwa [original],index,effective,changed,
    permission,by simpa only [original,htag] using wire⟩

theorem sameOutput (q : ExistingFlag src) : q.focus.output = q.output := by cases q; rfl
theorem previous (q : ExistingFlag src) (existing := false) (page : Option Nat := none) :
    noDefaultLib src existing page = .ok q.output ∧ q.output ≠ src ∧
    prefixWords q.output = .ok (flagWords (q.xs++[(0,q.terminal)])) := by
  obtain result := Editor.Dynamic.noDefaultLib_existing q.focus existing page
  rw [sameOutput] at result
  cases q; exact result
end Historical
