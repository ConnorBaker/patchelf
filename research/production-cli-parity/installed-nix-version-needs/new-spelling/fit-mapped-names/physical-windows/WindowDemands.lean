import RolePool
import VersionNameUse
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
namespace VersionSupport.PoolRecords.Window

def recordOK (v : View) (src : ByteArray) (ws : Words) (layers : List LoadPages)
    (base : Nat) (span : Span) : Bool :=
  match v.runtimeOrigin (some layers) src span.pos 16 with
  | .error _ => false
  | .ok area => decide (base ≤ span.pos ∧ span.pos % 4 = 0 ∧
      span.pos+16 ≤ 256^v.format.word ∧ Licensed src ws [area])

def recordsOK (v : View) (src : ByteArray) (ws : Words) (r : PathNameRole)
    (base : Nat) (entries : List DemandEntry) : Bool :=
  entries.all fun e => e.reads.all (recordOK v src ws r.layers base)

private theorem backing (v : View) (src : ByteArray) (ws : Words)
    (r t : PathNameRole) (hl : t.layers = r.layers) (base : Nat) (span : Span)
    (pass : recordOK v src ws r.layers base span = true) :
    Backed (image v src r base) (image v (emit src ws) t base) span := by
  cases orig : v.runtimeOrigin (some r.layers) src span.pos 16 with
  | error e => simp [recordOK,orig] at pass
  | ok area =>
    obtain ⟨lo,align,bound,lic⟩ := (by simpa [recordOK,orig] using pass :
      base ≤ span.pos ∧ span.pos % 4 = 0 ∧ span.pos+16 ≤ 256^v.format.word ∧ Licensed src ws [area])
    have after : v.runtimeOrigin (some r.layers) (emit src ws) span.pos 16 = .ok area := by
      simpa [View.runtimeOrigin] using orig
    have addr : base + (span.pos-base) = span.pos := by omega
    refine ⟨lo,?_,?_,?_⟩
    · simpa [translate,image,addr] using align
    · simpa [translate,image,addr] using bound
    · simp [translate,image,addr,Image.read,hl,View.runtimeBytes,orig,after,emit_read lic (by simp : area ∈ [area]),pure,Except.pure]

/-- The provider or auxiliary field designates a spelling in this role's pool.
    Its read window ends at, and includes, the original first NUL. -/
def glyph (a : Image) (area : Span) (va field : Nat) : Option Span := do
  let raw ← (a.read va 16).toOption
  let index := a.view.format.read raw field 4
  let name ← a.pool.lookup index
  return MappedPathSet.versionNameSpan area index name

def glyphs (a : Image) (area : Span) (es : List DemandEntry) : List Span :=
  es.flatMap fun e => (glyph a area e.address 4).toList ++
    e.reads.tail.filterMap (fun span => glyph a area span.pos 8)

private theorem glyph_kept (v : View) (src : ByteArray) (ws : Words)
    (r t : PathNameRole) (area : Span) (base va field : Nat) (uses : List Span)
    (backed : area.pos+area.len ≤ src.size) (before : r.pool = area.bytes src)
    (after : t.pool = area.bytes (emit src ws))
    (license : Licensed src ws uses)
    (registered : ∀ s, glyph (image v src r base) area va field = some s → s ∈ uses) :
    NamesAt (image v src r base) (image v (emit src ws) t base) va field := by
  intro raw got name seen
  let i := v.format.read raw field 4
  have read : (StringTable.mk (area.bytes src)).lookup i = some name := by
    simpa only [image,before,i] using seen
  have hit : glyph (image v src r base) area va field =
      some (MappedPathSet.versionNameSpan area i name) := by
    simp only [glyph,got,Except.toOption,seen,bind,Option.bind]
    rfl
  simpa only [image,after,i] using VersionNameUse.retained backed read license (registered _ hit)

abbrev Coord (rows : Array (Nat × Nat)) (tag value : Nat) :=
  dynamicValue rows tag "runtime string-table coordinate" "missing tag" = .ok value

theorem mapped_demands_licensed (v : View) (src : ByteArray) (ws : Words) (r : PathNameRole)
    (rows : Array (Nat × Nat)) (addr len : Nat) (area : Span) (base : Nat) (es : List DemandEntry)
    (strtab : Coord rows 5 addr) (strsz : Coord rows 10 len)
    (origin : v.runtimeOrigin (some r.layers) src addr len = .ok area)
    (sourcePool : r.pool = area.bytes src) (backed : area.pos+area.len ≤ src.size)
    (root : Root r base) (version : rows.filter (·.1 == 0x6ffffffe) = r.rows.filter (·.1 == 0x6ffffffe))
    (seen : readDemandChain v src r.layers ⟨r.pool⟩ base = .ok es)
    (names : Licensed src ws (glyphs (image v src r base) area es))
    (records : recordsOK v src ws r base es = true) :
    (do
      let (_,pool) ← v.mappedPool (emit src ws) r.layers rows
      let entries ← demandRows v (emit src ws) r.layers rows pool
      return entries.map fun (e : DemandEntry) => PathVersionNeeds.demand e.provider e.requirement) =
      .ok (es.map fun (e : DemandEntry) => PathVersionNeeds.demand e.provider e.requirement) := by
  let out := emit src ws
  let t := { r with rows, pool := area.bytes out }
  have sameOrigin : v.runtimeOrigin (some r.layers) out addr len = .ok area := by
    simpa [out,View.runtimeOrigin] using origin
  simp only [Coord] at strtab strsz
  have pool : v.mappedPool out r.layers rows = .ok (addr,area.bytes out) := by
    simp only [View.mappedPool,strtab,strsz,View.runtimeBytes,sameOrigin,bind,Except.bind,pure,Except.pure]
  have eq := role_ok (image v src r base) (image v out t base) r t rfl rfl
    root (version.trans root) rfl (by simp [image,out]) seen (by
      intro e mem
      refine ⟨fun s hit => backing v src ws r t rfl base s
        (List.all_eq_true.mp (List.all_eq_true.mp records e mem) s hit), ?_, ?_⟩
      · apply glyph_kept v src ws r t area base _ _ _ backed sourcePool rfl names
        intro s hit
        exact List.mem_flatMap.mpr ⟨e,mem,List.mem_append_left _ (by simp [hit])⟩
      · intro span member
        apply glyph_kept v src ws r t area base _ _ _ backed sourcePool rfl names
        intro s hit
        exact List.mem_flatMap.mpr ⟨e,mem,List.mem_append_right _
          (List.mem_filterMap.mpr ⟨span,member,hit⟩)⟩)
  have original : demandRows v src r.layers r.rows r.pool = .ok es := by
    unfold demandRows
    rw [root]
    exact seen
  change (do
    let (_,p) ← v.mappedPool out r.layers rows
    let entries ← demandRows v out r.layers rows p
    return entries.map fun (e : DemandEntry) => PathVersionNeeds.demand e.provider e.requirement) = _
  rw [pool]
  simpa only [PathVersionNeeds.role,original,t,image,bind,Except.bind,pure,Except.pure] using eq

end VersionSupport.PoolRecords.Window
#print axioms VersionSupport.PoolRecords.Window.mapped_demands_licensed
