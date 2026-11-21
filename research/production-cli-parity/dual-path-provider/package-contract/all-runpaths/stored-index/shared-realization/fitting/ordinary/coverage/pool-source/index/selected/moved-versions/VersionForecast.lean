import VCore
open Patchelf Elf ClassView StoredNeeded MappedPathSet I386Image PoolIndex PoolSource
namespace MovedVersions
open MappedRequirements
def readWord (f : Format) (b : File) (s : Span) := f.read (b.window s) 0 s.len
theorem trueWord (f : Format) (bs : ByteArray) (s : Span) :
    readWord f (SourceReads.actual bs) s = f.read bs s.pos s.len := by
  have eq := congrFun (congrFun (congrArg PoolIndex.Input.scalar (PoolIndex.sparse_eq bs [])) f) s
  simpa [readWord,SourceReads.actual,PoolIndex.sparseInput,PoolIndex.actualInput,PoolIndex.window_image,emit] using eq
def sections (project : Span → Nat → ByteArray → (Nat × List (Nat × Auxiliary)) → β) (b : File) (v : View) : Except String (List (List β)) := do
  let f := v.format
  Array.toList <$> v.sections.zipIdx.filterMapM fun (sec,i) => do
    if sec.kind != 0x6ffffffe then return none
    let some pool := v.sections[sec.link]? | throw "missing section VERNEED pool"
    need (sec.file.within b.size && pool.kind == 3 && pool.file.within b.size)
      "invalid section VERNEED extent or pool"
    let count := b.field f f.sectionTable (v.shBase i) .info
    need (count ≤ sec.file.len/16) "section VERNEED count exceeds extent"
    let (words,_) ← (vers (slice b) f sec.file sec.file.pos count).run ByteArray.empty
    let strings : StringTable := ⟨b.window pool.file⟩
    let demands ← words.mapM fun word => do
      let index := readWord f b word
      let some provider := strings.lookup index
        | throw "invalid section VERNEED provider"
      let (req,_) ← (req (slice b) f sec.file ⟨true,word,strings,strings⟩).run ByteArray.empty
      pure (project pool.file index provider req)
    return some demands


theorem sections_actual (b v) :
    sections versionNameSpans (SourceReads.actual b) v = PathVersionNeeds.sectionsWith versionNameSpans b v := by
  simp only [sections,PathVersionNeeds.sectionsWith,vers_actual,req_actual,trueWord]
  rfl
def runAux (v : View) (b : File) (layers : List LoadPages)
    (pool : StringTable) (va n : Nat) : Except String (List (Nat × Auxiliary) × List Span) := do
  let (_,as,rs) ← forIn [:n] (va,[],[]) fun i (va,as,rs) => do
    need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED auxiliary address"
    let raw ← SourceReads.bytes b v layers va 16
    let (a,next) ← StoredNeeded.auxiliaryAt v.format ⟨true,⟨0,4⟩,pool,pool⟩ raw (n-1-i == 0)
    return .yield (va+next,a::as,⟨va,16⟩::rs)
  return (as.reverse,rs.reverse)

def runChain (v : View) (b : File) (layers : List LoadPages)
    (pool : StringTable) (start : Nat) : Except String (List DemandEntry) := do
  let mut va := start
  let mut pending := []
  for _ in [:b.size/16+1] do
    need (va%4 == 0 && va+16 ≤ 256^v.format.word) "invalid mapped VERNEED address"
    let raw ← SourceReads.bytes b v layers va 16
    let code := v.format.read raw 4 4
    let some name := pool.lookup code | throw "invalid mapped VERNEED provider"
    let off := v.format.read raw 8 4
    let (rev,count) ← StoredNeeded.descriptor v.format (raw.extract 0 4) off b.size
    let (aux,reads) ← runAux v b layers pool (va+off) count
    pending := ⟨va,code,name,(rev,aux),⟨va,16⟩::reads⟩ :: pending
    let next := v.format.read raw 12 4
    if next == 0 then return pending.reverse
    need (next ≥ 16 && next%4 == 0) "invalid mapped VERNEED next link"
    va := va+next
  throw "unterminated mapped VERNEED chain"

def entries (v : View) (b : File) (layers : List LoadPages)
    (rows : Array (Nat × Nat)) (pool : ByteArray) : Except String (List DemandEntry) := do
  let tags := rows.filter (·.1 == 0x6ffffffe)
  if tags.isEmpty then return []
  let #[(_,start)] := tags | throw "duplicate runtime VERNEED"
  runChain v b layers ⟨pool⟩ start

def role (v : View) (b : File) (layers : List LoadPages) (rows : Array (Nat × Nat))
    (strings : ByteArray) (count : Nat) (previous : List Span) : Except String (List Span) := do
  let entries ← entries v b layers rows strings
  let mut reads := previous
  let mut spans := []
  if !entries.isEmpty then
    let addr ← dynamicValue rows 5 "ambiguous pool" "missing pool"
    let pool ← b.origin v layers addr strings.size
    for e in entries do
      reads := versionNameSpans pool e.providerIndex e.provider e.occurrences ++ reads
      spans := e.reads ++ spans
  if rows.any (·.1 == 0x6ffffff0) then
    let addr ← dynamicValue rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM"
    let _ ← SourceReads.bytes b v layers addr (count*2)
    spans := ⟨addr,count*2⟩::spans
  for span in spans do
    for j in [:span.len] do
      if let some off ← initialOffset layers b.size (span.pos+j) then
        reads := ⟨off,1⟩::reads
  return reads

def spans (b : File) (source : PathNameSource) :
    Except String (List Span) := do
  let mut reads := (← sections versionNameSpans b source.view).flatten.flatten
  for (_,roles) in source.worlds do
    for role in roles do
      let count := role.symbols.foldl (fun n syms => max n syms.size) 0
      reads ← MovedVersions.role source.view b role.layers role.rows role.pool count reads
  return reads

theorem spans_actual (b t) : spans (SourceReads.actual b) t = versionResources b t := by
  simp only [spans,versionResources,sections_actual]
  rfl

def forecast {s : Start src raw force} (q : Second s) (t : PathNameSource)
    (wire : s.plan.area.bytes (image (Staged.combined q) src) = copied s.plan raw) :
    E {ss // versionResources q.result t = .ok ss} := do
  let f := Staged.file src (Staged.combined q).words s.plan.area (copied s.plan raw)
  let ⟨ss,h⟩ ← getRead (spans f t)
  return ⟨ss,by simpa only [f,Staged.file_eq wire,spans_actual,Staged.result_combined q] using h⟩
end MovedVersions
#print axioms MovedVersions.forecast
