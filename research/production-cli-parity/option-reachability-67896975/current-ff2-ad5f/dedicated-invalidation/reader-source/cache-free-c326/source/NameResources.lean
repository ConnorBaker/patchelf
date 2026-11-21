import NoteResources
open Patchelf Elf ClassView StoredNeeded I386Image
namespace CacheRemoval
local instance : DecidableEq Span := fun a b => by
  cases a; cases b; simp only [Span.mk.injEq]; infer_instance
/-- The actual fresh lookup uses a licensed original name pool. A surviving
nonzero name index must retain its original section's spelling; zero names use
the original index-zero meaning. No lookup on output bytes is an admission. -/
def nameResources (src : ByteArray) (ws : Words) (v : View) :
    Except String {ns : ClassView.Section //
      (model src ws v.format).v.sections[(model src ws v.format).v.names]?=some ns ∧ ns.kind=3 ∧
      ((model src ws v.format).v.sections.any fun sec =>
        (StringTable.mk (ns.file.bytes (emit src ws))).lookup sec.name == some ".note.nixos.ldcache".toUTF8)=false} := do
  let m := model src ws v.format
  let some old := v.sections[v.names]? | throw "original section name pool absent"
  if _kind : old.kind=3 then
    match picked : m.v.sections[m.v.names]? with
    | none => throw "planned section name pool absent"
    | some ns =>
      if kind : ns.kind=3 then
        if same : ns.file=old.file then
          if licence : Licensed src ws [old.file] then
            let pool : StringTable := ⟨old.file.bytes src⟩
            let check (i : Fin m.v.sections.size) : Except String (PLift
                ((pool.lookup m.v.sections[i].name == some ".note.nixos.ldcache".toUTF8)=false)) := do
              let sec := m.v.sections[i]
              if zero : sec.name=0 then
                if empty : (pool.lookup 0 == some ".note.nixos.ldcache".toUTF8)=false then
                  return ⟨by simpa only [←zero] using empty⟩
                else throw "original index zero names the cache"
              else
                let some original := v.sections[i.val]? | throw "new section has no original name owner"
                if index : sec.name=original.name then
                  if safe : (pool.lookup original.name == some ".note.nixos.ldcache".toUTF8)=false then
                    return ⟨by
                      change (pool.lookup sec.name == some ".note.nixos.ldcache".toUTF8)=false
                      rw [index]; exact safe⟩
                  else throw "an original cache name survives"
                else throw "surviving section name index changed"
            let ⟨names⟩ ← allMembers (List.finRange m.v.sections.size) _ check
            return ⟨ns,rfl,kind,by
              rw [same,emit_read licence (by simp)]
              apply Array.any_eq_false.mpr
              intro i hi
              exact Bool.eq_false_iff.mp (names ⟨i,hi⟩ (by simp))⟩
          else throw "edits conflict with original section-name bytes"
        else throw "section name pool geometry changed"
      else throw "planned section name pool is not STRTAB"
  else throw "original section name pool is not STRTAB"
end CacheRemoval
#print axioms CacheRemoval.nameResources
