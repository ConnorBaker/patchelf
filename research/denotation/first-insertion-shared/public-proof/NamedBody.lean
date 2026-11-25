import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate

open Editor Editor.Header Editor.Dynamic
open private Image Image.active Image.ps Image.load Image.strtab Image.dynamic Image.pool Image.has
  sourcePages hasProgram prependBody place nameIndex require prefix_size from Editor.Dynamic
open private atIndex from Editor.StringPool

namespace FirstName

abbrev worlds (v : Image) := some (sourcePages (Image.ps v) (some (Image.strtab v,(Image.load v).info)))

/-- The parsed original supplies one resident spelling. Name assignment preserves its entire pool. -/
private theorem indexChoice (pool path : ByteArray) {hit : {i // StringPool.lookup pool i = .ok path}} (clean : 0 ∉ path.data) (zero : StringPool.lookup pool 0 = .ok .empty)
    (nonempty : path ≠ .empty) (resident : StringPool.stored pool path = some hit) :
    (nameIndex 0 path).run pool = .ok (hit.val,pool) := by
  have miss : atIndex pool path 0 = none := by
    unfold atIndex
    split <;> rename_i h <;> rw [zero] at h
    · cases h; simp [Ne.symm nonempty]
  simp [nameIndex,StateT.run,clean,StringPool.internAt,miss,resident]

/-- The head variant's actual constructor, including its post-splice table/terminator validation. -/
theorem body (q : SourceCut src) (v : Image) (path : ByteArray) (hit : {i // StringPool.lookup (Image.pool v) i = .ok path})
    (head : q.xs = []) (ending : q.ys = active ++ [stop])
    (originalStop : cellAt (format src) ((Image.dynamic v).file.bytes src) (Image.active v).length = .ok stop)
    (legacy : Image.has v 15 = false) (runpath : Image.has v 29 = false) (program : hasProgram (Image.ps v) = true)
    (cache : cacheMarker src = false) (clean : 0 ∉ path.data) (zero : StringPool.lookup (Image.pool v) 0 = .ok .empty)
    (nonempty : path ≠ .empty) (resident : StringPool.stored (Image.pool v) path = some hit)
    (fits : hit.val < 256^(format src).width)
    (room : ((Image.active v).length+1+1)*(2*(format src).width) ≤ (Image.dynamic v).file.len)
    (selection : prefixSite src (worlds v) true = .ok (q.site,q.table))
    (permitted : q.permits (29,hit.val) (worlds v)) :
    prependBody v src 29 [path] none false false = .ok (q.output (29,hit.val)) := by
  let item : WordRow := (29,hit.val)
  have bound := word_bound (format src)
  obtain ⟨original,rows,write⟩ := q.insert item (by change (29:Nat) ≠ 0; decide)
    (by change 29 < _; omega) fits
  have put := write (worlds v) permitted
  simp only [head,List.nil_append,List.length_nil] at original rows put
  have size : (prefixBytes (format src) [item] q.suffix).size = (q.suffix++q.spare).size := by
    rw [prefix_size,ByteArray.size_append,q.vacancy]; simp [Nat.add_comm]
  have named := Section.site_frame ".dynamic".toUTF8 (q.pre++q.left) (q.suffix++q.spare) _ (q.tail++q.post) q.site size
    (q.file ▸ q.free) (q.file ▸ q.named) q.apart
  have dirs := Section.rows_frame (q.pre++q.left) (q.suffix++q.spare) _ (q.tail++q.post) size (q.file ▸ q.free) true
  change Section.site (q.output item) _ = _ at named
  change Section.rows (q.output item) true = _ at dirs
  rw [← q.file] at dirs
  have same (w p) : prefixSite (q.output item) w p = prefixSite src w p := by
    simp only [prefixSite,named,q.named,dirs]
  have read : wordsIn (format src) (q.site.entry.file.bytes src) = .ok q.ys := by
    simpa only [prefixWords,q.mapped,bind,Except.bind] using original
  have fresh : wordsIn (format (q.output item)) (q.site.entry.file.bytes (q.output item)) = .ok (item::q.ys) := by
    simpa only [prefixWords,same,q.mapped,bind,Except.bind] using rows
  have chosen := indexChoice (Image.pool v) path clean zero nonempty resident
  have alloc : ((fun a => [((29:Nat),a)]) <$> nameIndex 0 path) (Image.pool v) =
      .ok ([(29,hit.val)],Image.pool v) := by
    change (Except.map (fun p => ([(29,p.1)], p.2)) ((nameIndex 0 path).run (Image.pool v))) = _
    rw [chosen]; rfl
  have placed : place v src (Image.pool v) none = .ok [] := by simp [place]; rfl
  have enough := Nat.sub_eq_zero_of_le room
  have final := (same (worlds v) true).trans selection
  have laste : (item :: q.ys).getLast? = some stop := by rw [ending,← List.cons_append]; exact List.getLast?_concat
  dsimp only [worlds] at selection final put
  dsimp only [item] at put final fresh laste
  simp [prependBody,legacy,runpath,program,cache,require,StateT.run]
  rw [alloc]
  simp [enough,placed,emit,selection,read,put,final,fresh,originalStop,laste,
    bind,Except.bind,pure,Except.pure]
  rfl

end FirstName

#print axioms FirstName.body
