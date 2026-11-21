import StableView
open Patchelf Elf ClassView StoredNeeded
namespace ModeVirtual
private def mark (a : Except String α) : Except String {x // a=.ok x} :=
  match a with
  | .ok x => .ok ⟨x,rfl⟩
  | .error e => .error e

def header (src : ByteArray) (ws : Words) : Except String (HeaderSource src ws) := do
  let ⟨f,encoding⟩ ← mark (identify src)
  let h := f.field src f.header 0
  if sizeFit : f.header.size≤src.size then
   if kind : h .kind=2 ∨ h .kind=3 then
    if ver : h .version=1 then
     if eh : h .ehsize=f.header.size then
      if ph : h .phentsize=f.program.size then
       if sh : h .shentsize=f.sectionTable.size then
        if ni : h .shstrndx<h .shnum then
         if pht : h .phoff+h .phnum*h .phentsize≤src.size then
          if sht : h .shoff+h .shnum*h .shentsize≤src.size then
           let sec := fun i => f.field src f.sectionTable (h .shoff+i*h .shentsize)
           let model := Fields.Columns.metadata f h
             (fun i => f.field src f.program (h .phoff+i*h .phentsize)) sec
           if inside : ∀ i : Fin (h .shnum),
               sec i .kind=8 ∨ sec i .offset+sec i .fileSize≤src.size then
            if names : ∀ i : Fin model.sections.size,
                model.sections[i].name=0 ∨ model.sections[i].name<
                  (if h .shstrndx=0 then 0 else (model.sections[h .shstrndx]?.map (·.file.len)).getD 0) then
             if idKeep : Licensed src ws [⟨0,7⟩] then
              if hKeep : Licensed src ws [⟨0,f.header.size⟩] then
               if pKeep : Licensed src ws [⟨h .phoff,h .phnum*h .phentsize⟩] then
                if sKeep : Licensed src ws [⟨h .shoff,h .shnum*h .shentsize⟩] then
                 return ⟨f,encoding,h,rfl,⟨sizeFit,kind,ver,eh,ph,sh,ni,pht,sht⟩,names,
                   fun i hi => inside ⟨i,hi⟩,idKeep,hKeep,pKeep,sKeep⟩
                throw "section header bytes conflict"
               throw "program header bytes conflict"
              throw "ELF header bytes conflict"
             throw "ELF identity bytes conflict"
            throw "invalid original section names"
           throw "invalid original section bounds"
          throw "invalid original section header bounds"
         throw "invalid original program header bounds"
        throw "invalid original name index"
       throw "invalid original section stride"
      throw "invalid original program stride"
     throw "invalid original header stride"
    throw "invalid original version"
   throw "invalid original file kind"
  throw "truncated original header"
end ModeVirtual
