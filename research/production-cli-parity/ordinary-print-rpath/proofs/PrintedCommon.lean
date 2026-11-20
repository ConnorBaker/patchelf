import PrintedHeader
import WinnerFacts

namespace Patchelf.Elf.ClassView.PrintPath
open StoredRunpath CommonPool

theorem common_read (reading : ReadsBoth src refs syms) :
    PrintPath.read src = .ok (some ((selected refs).getD {})) := by
  obtain ⟨r,ss,s,read,_,_,_,runtime⟩ := reading
  obtain ⟨root,rows,_,_⟩ := read_parts read
  obtain ⟨ts,i,tables,wide,elected,back,origin,_⟩ := header_program root
  have scan := rows_runtime root rows
  have nonzero : (r.head.program i .fileSize == 0) = false := by
    have width := backing_len back
    cases eq : r.head.program i .fileSize with
    | zero =>
      rw [eq] at width
      simp [Header.rows,Header.capacity,width,active] at rows
    | succ => simp
  have pages : r.head.v.i386Pages src = none := by simp [View.i386Pages,View.linuxI386,wide,guard]
  simp [PrintPath.read,tables,elected,nonzero,pages,direct,back,origin,need,scan,s.strtab,s.strsz,
    s.backing,fromPool_read runtime,bind,Except.bind,pure,Except.pure]
#print axioms common_read
end Patchelf.Elf.ClassView.PrintPath
