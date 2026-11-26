import GrowthAllocationClosure
import NeededFromGrowth
import Frame

namespace ElfDenotation.Growth.PoolMeaning

/-- The archive elects the span from the file. The substitution reads its bounded bytes. -/
def bytes (file : Buffer) (base extent : Nat) := file.toByteArray.extract base (base + extent)

private theorem buffer_roundtrip (file : Buffer) : Buffer.ofByteArray file.toByteArray = file := by
  have ext {a b : Buffer} (sz : a.size = b.size) (atByte : ∀ i, a.bytes i = b.bytes (i.cast sz)) : a = b := by
    cases a with | mk n f =>
      cases b with | mk m g =>
        cases sz; exact congrArg (Buffer.mk n) (funext atByte)
  apply ext (toByteArray_size _)
  intro i
  exact toByteArray_get file.bytes (i.cast (toByteArray_size _))

def observePool (input : ByteArray) : Except String ByteArray := do
  let source ← (observe.run (Buffer.ofByteArray input)).value
  return input.extract source.dynstrOffset (source.dynstrOffset+source.dynstrSize)

def nameAt (file : ByteArray) (index : Nat) : Except String ByteArray := do
  let pool ← observePool file
  Editor.StringPool.lookup pool index

private theorem size_bytes {file : Buffer} (bound : base + extent ≤ file.size) :
    (bytes file base extent).size = extent := by
  simp [bytes, ByteArray.size_extract, Buffer.toByteArray, toByteArray_size, Nat.min_eq_left bound]

private theorem get_bytes {file : Buffer} (h : i < (bytes file base extent).size) :
    (bytes file base extent)[i] = file.byte (base+i) := by
  have bound := ByteArray.getElem_extract_aux h
  have fits : base+i < file.size := by simpa [Buffer.toByteArray,toByteArray_size] using bound
  apply (ByteArray.getElem_extract (b := file.toByteArray) (start := base) (stop := base+extent) (h := h)).trans
  simpa [Buffer.toByteArray,Buffer.byte,fits] using toByteArray_get file.bytes ⟨base+i,fits⟩

/-- The reallocated bytes are the entire original loader span followed by the requested spelling. -/
theorem emitted (file : Buffer) (p : Plan file) :
    bytes (execute file p) (p.placement.fileOffset file) (poolSize p.source p.request) =
      bytes file p.source.dynstrOffset p.source.dynstrSize ++ p.request.data.toByteArray.push 0 := by
  have oldSize := size_bytes p.admitted.poolBound
  have newSize := size_bytes (Nat.le_of_eq (grown_pool_file_end file p))
  apply ByteArray.ext_getElem
  · rw [newSize]
    simp [oldSize,poolSize,Nat.add_assoc]
  · intro i hi _
    rw [get_bytes]
    by_cases old : i < p.source.dynstrSize
    · rw [ByteArray.getElem_append_left (by simpa [oldSize] using old),get_bytes]
      exact copiedPool_execute file p ⟨i,old⟩
    · have hi' : i < p.source.dynstrSize + p.request.data.length + 1 := by
        rw [newSize] at hi; exact hi
      let j : Fin (p.request.data.length+1) := ⟨i-p.source.dynstrSize,by omega⟩
      have idx : p.source.dynstrSize+j.val = i := by dsimp [j]; omega
      have h := requestBytes_execute file p j
      rw [Nat.add_assoc,idx] at h
      rw [h,ByteArray.getElem_append_right (by rw [oldSize]; omega)]
      have tail : p.request.data.toByteArray.push 0 = (List.ofFn (nulTerminated p.request.data)).toByteArray := by
        rw [nulTerminated_list,List.toByteArray_append']
        exact ByteArray.append_toByteArray_singleton.symm
      simp only [tail,oldSize,List.getElem_toByteArray,List.getElem_ofFn,j]

/-- Original admission yields the exact pool through its independently re-executed reader. -/
theorem of_supported (file : Buffer) (request : ByteString) (supported : Supported file request) :
    ∃ p : Plan file, plan file request = .ok p ∧
      let original := bytes file p.source.dynstrOffset p.source.dynstrSize
      observePool file.toByteArray = .ok original ∧
      observePool (execute file p).toByteArray = .ok (original ++ request.data.toByteArray.push 0) := by
  obtain ⟨p,planned⟩ := supported_plan_success file request supported
  obtain ⟨values,found,_,_,_,base,extent,_,_⟩ := execute_observe_semantics file p
  refine ⟨p,planned,?_,?_⟩
  · simp [observePool,buffer_roundtrip,p.observed,bytes]
  · simpa [observePool,buffer_roundtrip,bytes,found,Allocation.dynstrOffset,Allocation.dynstrSize,base,extent,
      ← plan_request file request p planned] using congrArg (Except.ok (ε := String)) (emitted file p)

/-- Every successfully read index of each covered source extent survives in the
    freshly elected pool. The appended spelling is read by the same byte reader. -/
theorem supported_names (file : Buffer) (request : ByteString) (supported : Supported file request) :
    ∃ p : Plan file, plan file request = .ok p ∧
      nameAt (execute file p).toByteArray p.source.dynstrSize = .ok request.data.toByteArray ∧
      ∀ extent ≤ p.source.dynstrSize, ∀ i name,
        Editor.StringPool.lookup (bytes file p.source.dynstrOffset extent) i = .ok name →
          nameAt (execute file p).toByteArray i = .ok name := by
  obtain ⟨p,planned,_,after⟩ := of_supported file request supported
  have size := size_bytes p.admitted.poolBound
  refine ⟨p,planned,?_,?_⟩
  · have allocated := Editor.StringPool.allocated (bytes file p.source.dynstrOffset p.source.dynstrSize)
        request.data.toByteArray (by simpa using fun h => request.clean 0 h rfl)
    simpa only [nameAt,after,Bind.bind,Except.bind,size] using allocated
  · intro extent covered i name seen
    have split := ByteArray.extract_eq_extract_append_extract (a := file.toByteArray)
      (p.source.dynstrOffset+extent) (Nat.le_add_right _ _) (Nat.add_le_add_left covered _)
    have old : Editor.StringPool.lookup (bytes file p.source.dynstrOffset p.source.dynstrSize) i = .ok name := by
      rw [bytes,split]
      exact Editor.StringPool.retained _ _ seen
    simpa only [nameAt,after,Bind.bind,Except.bind] using Editor.StringPool.retained _ _ old

/-- If the archive input elects the join of two independently supplied original
    reader values, its actual serialized output realizes their common extension. -/
theorem supported_common (file : Buffer) (request : ByteString) (supported : Supported file request)
    (runtime linked : ByteArray)
    (joint : ElfTheory.Indirect.commonPrefix? runtime linked = (observePool file.toByteArray).toOption) :
    ∃ p : Plan file, plan file request = .ok p ∧ ∃ pool index,
      observePool (execute file p).toByteArray = .ok pool ∧
      ElfTheory.Indirect.appendCommon? runtime linked request.data.toByteArray = some (pool,index) ∧
      ElfTheory.Indirect.Retains runtime pool ∧ ElfTheory.Indirect.Retains linked pool ∧
      ElfTheory.Indirect.spelling pool index = some request.data.toByteArray := by
  obtain ⟨p,planned,before,after⟩ := of_supported file request supported
  rw [before] at joint
  exact ⟨p,planned,_,_,after,ElfTheory.Indirect.appendCommon_realizes joint
    (by simpa using fun h => request.clean 0 h rfl)⟩

open Editor.Header

/-- Normalizing the two index bounds frames the original common-pool bytes. -/
theorem setExtents_frame {src out : ByteArray} {pool : Area} {d s : Nat}
    (room : pool.stop ≤ src.size) (prepared : setExtents src pool d s = some out) :
    pool.bytes out = pool.bytes src := by
  simp only [setExtents,guard] at prepared
  split at prepared <;> simp at prepared
  rename_i tested
  rw [← prepared]
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at tested
  let f := format src
  change pool.bytes (emit src [(d,f.encode pool.len 8),(s,f.encode pool.len 8)]) = _
  have width : (f.encode pool.len 8).size = 8 := by
    unfold f
    cases h : (format src).big <;> simp [Format.encode, le, ByteArray.size,h]
  have apart (pos : Nat) (disjoint : pool.overlaps ⟨pos,8⟩ = false) :
      min (pos+(f.encode pool.len 8).size) pool.stop ≤ max pos pool.pos := by
    simp [Area.overlaps,Area.stop] at disjoint
    rw [width]; unfold Area.stop
    apply Classical.byContradiction
    intro h
    have lt : pool.pos < pos + 8 := by omega
    have overlap := disjoint (by omega) (by simp [lt])
    have within : pos < pool.pos + pool.len := by omega
    simp [within] at overlap
  apply OldStorage.emit_keeps _ _ [pool] _ ?_ (by simp) room
  simp only [preserves, List.all_cons, List.all_nil, Bool.and_true,
    Std.Rco.HasRcoIntersection.intersection, ge_iff_le, apart d tested.1.1, apart s tested.1.2,
    decide_true, Bool.true_or]


/-- Two original bounded views of one span. Only directory election on the normalized
    source is assumed. The two-field write supplies byte agreement with the original. -/
theorem normalized_common {src normalized : ByteArray} {pos a b d s : Nat} {p : ByteArray}
    (ra : pos+a ≤ src.size) (rb : pos+b ≤ src.size)
    (chosen : ElfTheory.Indirect.commonPrefix? (src.extract pos (pos+a)) (src.extract pos (pos+b)) = some p)
    (prepared : setExtents src ⟨pos,p.size⟩ d s = some normalized) (root : Allocation)
    (elected : (observe.run (Buffer.ofByteArray normalized)).value = .ok root)
    (base : root.dynstrOffset = pos) (extent : root.dynstrSize = p.size) :
    ElfTheory.Indirect.commonPrefix? (src.extract pos (pos+a)) (src.extract pos (pos+b)) =
      (observePool (Buffer.ofByteArray normalized).toByteArray).toOption := by
  have area : (⟨pos,p.size⟩ : Area).bytes src = p ∧ pos+p.size ≤ src.size := by
    unfold ElfTheory.Indirect.commonPrefix? at chosen
    split at chosen
    · cases chosen; simp [Area.bytes,Area.stop,ByteArray.size_extract,rb]
    · split at chosen
      · cases chosen; simp [Area.bytes,Area.stop,ByteArray.size_extract,ra]
      · contradiction
  have same := (setExtents_frame (pool := ⟨pos,p.size⟩) area.2 prepared).trans area.1
  rw [chosen,show (Buffer.ofByteArray normalized).toByteArray = normalized from byteArray_roundtrip _]
  simpa [observePool,elected,base,extent,Area.bytes,Area.stop,Except.toOption] using congrArg some same.symm

end ElfDenotation.Growth.PoolMeaning
