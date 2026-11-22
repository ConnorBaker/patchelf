import Patchelf.Elf.PathSymbolNames
open Patchelf Elf ClassView
namespace StoredSections
abbrev E := Except String
abbrev State := MProd (Array PathNameRole) DeclaredSymbolNames
def area (s : ClassView.Section) (f : Format) : Span := ⟨s.file.pos,s.file.len/f.dynamic.size*f.dynamic.size⟩

def step (v : View) (f : Format) (data : ByteArray) (sec : ClassView.Section) (st : State) : E (ForInStep State) := do
  if sec.kind == 11 || sec.kind == 6 then
    let some pool := v.sections[sec.link]? | throw "missing linked string table"
    need (sec.file.within data.size && pool.file.within data.size) "name source outside file"
    let bytes := pool.file.bytes data
    if sec.kind == 11 then
      return .yield ⟨st.1,st.2.push (← StoredRunpath.names f (sec.file.bytes data) bytes)⟩
    else
      let rows ← f.rows data (area sec f)
      return .yield ⟨st.1.push ⟨sec.file,0,[],rows,bytes,#[],← pathRoleStrings bytes rows,#[]⟩,st.2⟩
  return .yield st

def run (v : View) (f : Format) (data : ByteArray) : E State :=
  forIn v.sections ⟨#[],#[]⟩ (step v f data)
end StoredSections
