import GrowCapture
import Patchelf.CLI.PathRows
open Patchelf.Elf Patchelf.CLI GrowRows
namespace FixedOrigin.Multiple

deriving instance DecidableEq for StringTable, DynEntry, Symbol, SectionContent, Section, ElfIdent, ElfHeader, ElfFile
def update (e : ElfFile) (pool : StringTable) (rows : Array DynEntry) (i lo hi : Nat) (path : ByteArray) :=
  let bytes := rewritePathRange pool.bytes lo hi path
  let out := rows.mapIdx fun n r => if n == i then {tag := DynTag.runpath, value := bytes.size.toUInt64} else r
  Adapter.applyOpt (Adapter.applyOpt e e.dynamicIdx (some out) .dynamic) e.dynstrIdx
    (some (((StringTable.mk bytes).appendPathBytes path).toTable)) .strtab

structure Route (h : Source src e path) where
  rows : Array DynEntry
  pool : StringTable
  i : Nat
  lo : Nat
  hi : Nat
  rowRead : e.dynamic = some rows
  poolRead : e.dynstr = some pool
  run : finalTagIndex rows .runpath = some i
  noRp : finalTagIndex rows .rpath = none
  elected : rows[i]? = some h.row
  strings : (e.dynstrIdx.bind (e.sections[·]?)).isSome
  bounds : ((selected src e h.v h.row path).map Prod.fst) = some (lo,hi)
  short : hi-lo < path.size
  model : update e pool rows i lo hi path = h.edited false
  noGrowth : (coverDynamicGrowth? src e ((PoolGrowth.extend? e (h.edited false)).getD (h.edited false))).isNone

theorem multiple_exact (h : Source src e path) (a : Route h) :
    replaceMultiplePathsBytes {} src e path =
      .ok (.bytes (encodePathEditWith {} src e (h.edited false))) := by
  letI : LawfulBEq ByteArray := ClassView.byteArrayLawfulBEq
  have ne : (h.old == path) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro z
    have size := h.grow
    rw [z] at size
    exact Nat.lt_irrefl _ size
  have old : a.pool.lookup h.row.value.toNat = some h.old := by simpa only [a.poolRead,Option.bind_some] using h.spelling
  have dyn : e.dynamicIdx.bind (e.sections[·]?) = some h.area := by simp [h.idx,h.areaRead]
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp a.strings
  have bounds := a.bounds
  unfold selected at bounds
  cases hit : exclusiveSlotAt? src e h.v h.row none (some path) with
  | none => simp [hit] at bounds
  | some cell =>
    rcases cell with ⟨⟨lo,hi⟩,slot⟩
    have eq : (lo,hi) = (a.lo,a.hi) := by simpa only [hit,Option.map_some,Option.some.injEq] using bounds
    have narrow : ¬ path.size ≤ hi-lo := by have := a.short; cases eq; omega
    have larger : ¬ path.size ≤ h.old.size := by have := h.grow; omega
    have grow : path.size > h.old.size := h.grow
    simp only [replaceMultiplePathsBytes,h.pool,withVersionPath,h.defs,bind,Except.bind,pure,Except.pure,Bool.false_eq_true,↓reduceIte,
      a.rowRead,a.poolRead,a.run,a.noRp,Option.orElse_some,a.elected,old,dyn,hs,ne,Bool.false_and,
      h.adapted,Except.mapError,hit,narrow,larger,grow]
    simpa [update,eq] using congrArg (fun ed => Except.ok (ε:=CliError) (RunResult.bytes (encodePathEditWith {} src e ed))) a.model

theorem ordinary_same (h : Source src e path) (a : Route h) :
    encodeEditWith none e (h.edited false) = encodeEditWith none e (h.edited false) (some src) := by
  have off := Option.isNone_iff_eq_none.mp a.noGrowth
  simp [encodeEditWith,off]

end FixedOrigin.Multiple
