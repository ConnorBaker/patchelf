import HeaderProjection
namespace Patchelf.Elf.ClassView
open DormantFrame

def viewRows (h p s : ByteArray) (size po so : Nat) :=
  viewTables h size (fun f base => f.field p f.program (base-po))
    (fun f base => f.field s f.sectionTable (base-so))

theorem viewEncodedRows (b h p s : ByteArray) (len po pn ps so sn ss : Nat) (f : Format)
    (size : b.size = len) (bytes : b.extract 0 64 = h) (format : identify h = .ok f)
    (span : f.header.size ≤ 64) (large : 64 ≤ len)
    (prog : b.extract po (po+pn*ps) = p) (sect : b.extract so (so+sn*ss) = s)
    (programAt : f.field h f.header 0 .phoff = po) (sectionAt : f.field h f.header 0 .shoff = so)
    (phnum : f.field h f.header 0 .phnum = pn) (shnum : f.field h f.header 0 .shnum = sn)
    (phsize : f.field h f.header 0 .phentsize = ps) (shsize : f.field h f.header 0 .shentsize = ss)
    (pstride : f.program.size ≤ ps) (sstride : f.sectionTable.size ≤ ss) :
    view b = viewRows h p s len po so := by
  unfold view viewRows
  rw [size,viewHeader b h len f _ _ size bytes format span large]
  apply tables_callbacks
  · intro g fg i hi slot _
    rw [format] at fg; cases fg
    rw [phnum] at hi
    rw [programAt,phsize,Nat.add_sub_cancel_left]
    have within : i*ps + f.program.size ≤ pn*ps :=
      Nat.le_trans (Nat.add_le_add_left pstride _) (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right ps hi)
    rw [fieldExtract _ _ _ _ _ _ _ within,prog]
  · intro g fg i hi
    rw [format] at fg; cases fg
    rw [shnum] at hi
    rw [sectionAt,shsize,Nat.add_sub_cancel_left]
    funext slot
    have within : i*ss + f.sectionTable.size ≤ sn*ss :=
      Nat.le_trans (Nat.add_le_add_left sstride _) (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right ss hi)
    rw [fieldExtract _ _ _ _ _ _ _ within,sect]
#print axioms viewEncodedRows
end Patchelf.Elf.ClassView
