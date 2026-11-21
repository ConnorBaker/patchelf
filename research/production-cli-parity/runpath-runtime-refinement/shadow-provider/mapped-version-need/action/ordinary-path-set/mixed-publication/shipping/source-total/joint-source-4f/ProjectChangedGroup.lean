import ProjectFile
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement
open ClassView.NeededRoleRows VersionSupport.PoolRecords VersionWord.Joint
namespace MixedStorage
set_option linter.unusedSimpArgs false

theorem origin_eq (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (va n : Nat) :
    v.runtimeOrigin (some ls) (emit src ws) va n = v.runtimeOrigin (some ls) src va n := by
  simp [View.runtimeOrigin,bind,Except.bind]

def chunk (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages)
    (valid : Licensed src ws []) (va : Nat) :
    Except String {raw // v.runtimeBytes (some ls) (emit src ws) va 16 = .ok raw} := do
  let ⟨s,origin⟩ ← record (v.runtimeOrigin (some ls) src va 16)
  let ⟨fit⟩ ← needProof (s.pos+s.len ≤ src.size) "version record outside source"
  return ⟨poolCells src ws s,by simp [View.runtimeBytes,origin_eq,origin,poolCells_emitted valid fit,pure,Except.pure]⟩

def aux (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages)
    (valid : Licensed src ws []) (pool : StringTable) (va : Nat) (n : Nat) :
    Except String {pair // auxiliaryValues v (emit src ws) ls pool va n = .ok pair} := do
  match n with
  | 0 => return ⟨([],[]),by rw [CountedTraversal.auxiliaryValues_eq_reference]; rfl⟩
  | n+1 =>
    let ⟨aligned⟩ ← needProof ((va%4 == 0 && va+16 ≤ 256^v.format.word) = true) "unsupported auxiliary address"
    let ⟨raw,read⟩ ← chunk v src ws ls valid va
    let ⟨(entry,next),cell⟩ ← record (auxiliaryAt v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n == 0))
    let ⟨(tail,rs),rest⟩ ← aux v src ws ls valid pool (va+next) n
    return ⟨(entry::tail,⟨va,16⟩::rs),by
      rw [CountedTraversal.auxiliaryValues_succ]
      simp [aligned,read,cell,rest,need,bind,Except.bind,pure,Except.pure]⟩

private def adapt (v : View) (src : ByteArray) (ls : List LoadPages) (pool : StringTable) (e : DemandEntry) :
    Except String MappedRequirements.Entry := do
  let header ← v.runtimeOrigin (some ls) src e.address 16
  need (e.occurrences.2.length ≤ (src.size-header.pos)/16) "invalid version auxiliary descriptor"
  for slice in e.reads do
    need (e.address ≤ slice.pos &&
      (v.runtimeOrigin (some ls) src slice.pos slice.len).toOption ==
        some ⟨header.pos+(slice.pos-e.address),slice.len⟩)
      "unsupported mapped VERNEED auxiliary backing"
  return ⟨⟨true,⟨header.pos+4,4⟩,pool,pool⟩,e.provider,e.reads,e.requirement⟩

private theorem adapt_eq (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (pool : StringTable) (e : DemandEntry) :
    adapt v (emit src ws) ls pool e = adapt v src ls pool e := by simp only [adapt,origin_eq,emit_size]

def group (v : View) (src : ByteArray) (ws : Words) (ls : List LoadPages) (valid : Licensed src ws [])
    (rows : Array (Nat × Nat)) (pool : ByteArray) : Except String (ProjectedGroup v src ls rows pool ws) := do
  let tags := rows.filter (·.1 == 0x6ffffffe)
  let some (_,va) := tags[0]? | throw "expected runtime VERNEED"
  let ⟨one⟩ ← needProof (tags = #[(0x6ffffffe,va)]) "ambiguous runtime VERNEED"
  let ⟨aligned⟩ ← needProof ((va%4 == 0 && va+16 ≤ 256^v.format.word) = true) "unsupported parent address"
  let ⟨raw,read⟩ ← chunk v src ws ls valid va
  let f := v.format
  let code := f.read raw 4 4
  match h : (StringTable.mk pool).lookup code with
  | none => throw "missing projected provider"
  | some provider =>
    let off := f.read raw 8 4
    let ⟨(rev,n),desc⟩ ← record (descriptor f (raw.extract 0 4) off src.size)
    let ⟨(cs,rs),more⟩ ← aux v src ws ls valid ⟨pool⟩ (va+off) n
    let ⟨stop⟩ ← needProof (f.read raw 12 4 = 0) "expected one version parent"
    let e : DemandEntry := ⟨va,code,provider,(rev,cs),⟨va,16⟩::rs⟩
    let a : Image := ⟨v,emit src ws,ls,⟨pool⟩,0⟩
    have parentRead : parent a va = .ok (e,0) := by
      dsimp [code,f,off] at h desc more stop
      simp [parent,a,Image.read,Image.aux,aligned,need,read,emit_size,h,desc,more,stop,e,code,f,bind,Except.bind,pure,Except.pure]
    have chain : readDemandChain v (emit src ws) ls ⟨pool⟩ va = .ok [e] := by
      rw [parent_fold a va]
      simp [parents,parentRead,bind,Except.bind,pure,Except.pure]
    let ⟨entry,ok⟩ ← record (adapt v src ls ⟨pool⟩ e)
    return ⟨[entry],by
      unfold atRows
      rw [show rows.filter (·.1 == 0x6ffffffe) = _ from one]
      change readChain v (emit src ws) ls ⟨pool⟩ va = _
      change (readDemandChain v (emit src ws) ls ⟨pool⟩ va >>= List.mapM (adapt v (emit src ws) ls ⟨pool⟩)) = _
      simp [chain,List.mapM_cons,List.mapM_nil,adapt_eq,ok,bind,Except.bind,pure,Except.pure]⟩
end MixedStorage
#print axioms MixedStorage.group
