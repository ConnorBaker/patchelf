import Patchelf.Elf.ClassCacheInvalidation
open Patchelf.Elf
namespace Patchelf.Elf.ClassView
private theorem role_map (f : Format) (rs : List MappedRequirements.Role) :
 MappedRequirements.rolesMeaning f (rs.map (fun r => {r with strings := #[]})) [] =
 MappedRequirements.rolesMeaning f rs [] := by
 simp only [MappedRequirements.rolesMeaning, List.map_map]
 rfl
theorem cache_roles_projection (v w : View) (rs ss : List MappedRequirements.Role) :
 (MappedRequirements.Source.meaning ⟨v,[],#[],rs.map (fun r => {r with strings := #[]}),[],[]⟩ [] =
 MappedRequirements.Source.meaning ⟨w,[],#[],ss.map (fun r => {r with strings := #[]}),[],[]⟩ []) ↔
 cacheRoleMeaning v rs = cacheRoleMeaning w ss := by
 simp only [MappedRequirements.Source.meaning, role_map, cacheRoleMeaning]
 constructor
 · intro h; exact congrArg (fun x => x.2.2) h
 · intro h
   have len := congrArg (fun x => x.2.2.1.length) h
   simp only [MappedRequirements.rolesMeaning, List.length_map] at len
   simp [MappedRequirements.Source.names, List.map_map, Function.comp_def, h, List.map_const', len]
#print axioms cache_roles_projection
end Patchelf.Elf.ClassView
