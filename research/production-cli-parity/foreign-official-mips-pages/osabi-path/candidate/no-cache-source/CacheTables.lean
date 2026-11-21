import HeaderView
import Origin
import Trace
open Patchelf Elf ClassView StoredNeeded
namespace OsAbiCheck
set_option linter.unusedSimpArgs false
private theorem changedPrefix (src : ByteArray) (code : UInt8) (n : Nat) (wide : 7<n) (fit : 7<src.size) :
    (src.set! 7 code).extract 0 n = (src.extract 0 n).set! 7 code := by
  apply ByteArray.ext
  change 7<src.data.size at fit
  have bound : 7<min n src.data.size := by omega
  simp [ByteArray.data_extract,ByteArray.set!,Array.set!,Array.setIfInBounds,fit,Array.extract_set,bound,ByteArray.size,-ByteArray.size_data]

def pht (f : Format) (hdr : ByteArray) : Span :=
  let h := f.field hdr f.header 0
  ⟨h .phoff,h .phnum*h .phentsize⟩
def sht (f : Format) (hdr : ByteArray) : Span :=
  let h := f.field hdr f.header 0
  ⟨h .shoff,h .shnum*h .shentsize⟩

private theorem viewHeaders (old new : ByteArray) (f : Format) (size : Nat) (p s : Format → Nat → Slot → Nat)
    (o : identify old=.ok f) (n : identify new=.ok f) (length : new.size=old.size)
    (fields : ∀ k, k≠.ident → f.field new f.header 0 k=f.field old f.header 0 k) :
    viewTables new size p s=viewTables old size p s := by
  simp only [viewTables,o,n,bind,Except.bind,length,fields .kind (by intro h; cases h),
    fields .phoff (by intro h; cases h),
    fields .phnum (by intro h; cases h),
    fields .phentsize (by intro h; cases h),
    fields .shoff (by intro h; cases h),
    fields .shnum (by intro h; cases h),
    fields .shentsize (by intro h; cases h),
    fields .shstrndx (by intro h; cases h),
    fields .version (by intro h; cases h),
    fields .ehsize (by intro h; cases h)]

private theorem lift_run (r : Except String α) :
    (liftE r).run src=r.map (fun x => (x,[])) := by cases r <;> rfl
private theorem bind_run (q : Q α) (k : α → Q β) :
    (q >>= k).run src = (do let (x,l) ← q.run src; let (y,t) ← (k x).run src; return (y,l++t)) := rfl
private theorem pure_run (x : α) : (pure x : Q α).run src=.ok (x,[]) := rfl

abbrev hdr (src : ByteArray) (f : Format) := (⟨0,f.header.size⟩:Span).bytes src

theorem tables_frame (src mid : ByteArray) (f : Format) (n : Nat)
    (idO : identify ((⟨0,16⟩:Span).bytes src)=.ok f)
    (idM : identify ((⟨0,16⟩:Span).bytes mid)=.ok f)
    (ho : identify (hdr src f)=.ok f) (hm : identify (hdr mid f)=.ok f)
    (len : (hdr mid f).size=(hdr src f).size)
    (fields : ∀ k, k≠.ident → f.field (hdr mid f) f.header 0 k=f.field (hdr src f) f.header 0 k)
    (pr : (pht f (hdr src f)).bytes mid=(pht f (hdr src f)).bytes src)
    (se : (sht f (hdr src f)).bytes mid=(sht f (hdr src f)).bytes src) :
    (tables n).run mid=(tables n).run src := by
  dsimp only [pht,sht] at pr se
  simp only [tables,bind_run,lift_run,guardQ,fetch,pure_run,idM,idO,Except.map,bind,thenQ,give,Except.bind,
    pure,Except.pure, hdr,len,fields .phoff (by intro h; cases h),fields .phnum (by intro h; cases h),
    fields .phentsize (by intro h; cases h),fields .shoff (by intro h; cases h),fields .shnum (by intro h; cases h),
    fields .shentsize (by intro h; cases h),pr,se,viewHeaders _ _ _ _ _ _ ho hm len fields]

private theorem id_edit (src : ByteArray) (code : UInt8) (fit : 7<src.size) :
    identify (src.set! 7 code)=identify src := by
  have magic : (src.set! 7 code).extract 0 4=src.extract 0 4 := by
    apply ByteArray.ext
    change 7<src.data.size at fit
    simp [ByteArray.data_extract,ByteArray.set!,Array.set!,Array.setIfInBounds,fit,Array.extract_set,
      ByteArray.size,-ByteArray.size_data] <;> omega
  simp only [identify,magic,assigned src code fit 4,assigned src code fit 5,assigned src code fit 6]
  rfl

theorem header_tables (src : ByteArray) (code : UInt8) (fit : 7<src.size)
    (encoding : identify src=.ok f)
    (pr : Licensed src (words code) [pht f (hdr src f),sht f (hdr src f)]) :
    (tables src.size).run (src.set! 7 code)=(tables src.size).run src := by
  have seven : 7<f.header.size := by cases f with | mk wide msb => cases wide <;> cases msb <;> decide
  have whole : 7<(hdr src f).size := by simp [hdr,Span.bytes,ByteArray.size_extract]; omega
  have patch : hdr (src.set! 7 code) f=(hdr src f).set! 7 code := by simpa [hdr,Span.bytes] using changedPrefix src code _ seven fit
  have sz : (src.set! 7 code).size=src.size := by rw [←emit_header src code fit,emit_size]
  have ie := (id_edit src code fit).trans encoding
  have first (b : ByteArray) (n : Nat) (h : 7≤n) :
      identify ((⟨0,n⟩:Span).bytes b)=identify b := by simpa [Span.bytes] using (identify_prefix (src:=b) h)
  apply tables_frame src _ f
  · exact (first _ 16 (by decide)).trans encoding
  · exact (first _ 16 (by decide)).trans ie
  · exact (first _ _ (by omega)).trans encoding
  · exact (first _ _ (by omega)).trans ie
  · simp [hdr,Span.bytes,ByteArray.size_extract,sz]
  · intro k hk; rw [patch]; exact field_header _ _ _ whole _ hk
  · rw [←emit_header src code fit]; exact emit_read pr (by simp)
  · rw [←emit_header src code fit]; exact emit_read pr (by simp)
end OsAbiCheck
#print axioms OsAbiCheck.header_tables
