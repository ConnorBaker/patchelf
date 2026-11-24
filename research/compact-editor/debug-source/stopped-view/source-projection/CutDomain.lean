import Insertion
open Editor Header
open private middle write_middle from Editor.DynamicPrefixProof
namespace Editor.Dynamic

def SourceCut.asInsertion (q : SourceCut src) (item : WordRow) (active : item.1 ≠ 0)
    (tagFits : item.1 < 256^(format src).width) (valueFits : item.2 < 256^(format src).width) :
    {out : InsertAt src item // out.xs = q.xs ∧ out.ys = q.ys ∧ out.site = q.site ∧
      out.window.table = q.table ∧ out.output = q.output item} := by
  let f := format src
  let row := f.encode item.1 f.width ++ f.encode item.2 f.width
  let put := insertionWrite src q.site q.xs q.ys item
  have pos : put.1 = (q.pre++q.left).size := by simp [put,insertionWrite,q.area,q.start]
  have endPos : q.site.entry.file.pos+(q.xs++q.ys).length*(2*f.width) = (q.pre++q.left).size+q.suffix.size := by
    simp [q.area,q.start,q.span,List.length_append,Nat.add_mul,f]; omega
  have original : src.extract (q.pre++q.left).size ((q.pre++q.left).size+q.suffix.size) = q.suffix := by
    exact (congrArg (fun b : ByteArray => b.extract (q.pre++q.left).size ((q.pre++q.left).size+q.suffix.size)) q.file).trans
      (by simpa only [ByteArray.append_assoc] using middle (q.pre++q.left) q.suffix (q.spare++(q.tail++q.post)))
  have pp : q.site.entry.file.pos+q.xs.length*(2*f.width) = (q.pre++q.left).size := pos
  have raw : put.2 = row++q.suffix := by
    simp only [put,insertionWrite,prefixPayload,show format src = f from rfl,pp,endPos,original]; rfl
  have width : (row++q.suffix).size = (q.suffix++q.spare).size := by
    simp [row,encode_size,q.vacancy,f]; omega
  have size : put.2.size = (q.suffix++q.spare).size := raw ▸ width
  have len := congrArg ByteArray.size q.file
  have room : q.site.entry.file.stop ≤ src.size := by
    rw [q.area,len]; simp only [Area.stop,ByteArray.size_append]; omega
  have fits : put.1+put.2.size ≤ src.size := by rw [pos,size,len]; simp
  let win : PrefixWindow src put := ⟨q.site,q.table,q.named,q.mapped,room,fits,
    by rw [pos,size];exact q.free,by rw [pos,size];exact q.apart⟩
  have eqn : emit src [put] = q.output item := by
    change put.2.copySlice 0 src put.1 put.2.size = q.output item
    rw [pos,raw]
    have h := write_middle (q.pre++q.left) (q.suffix++q.spare) (row++q.suffix) (q.tail++q.post) width
    rw [←q.file] at h
    exact h
  obtain ⟨read,updated,_⟩ := q.insert item active tagFits valueFits
  have source : wordsIn f (q.site.entry.file.bytes src) = .ok (q.xs++q.ys) := by
    simpa only [prefixWords,q.mapped,bind,Except.bind] using read
  have fresh := win.read
  rw [eqn,updated] at fresh
  exact ⟨⟨q.xs,q.ys,q.site,win,rfl,source,fresh.symm⟩,rfl,rfl,rfl,rfl,eqn⟩

end Editor.Dynamic
