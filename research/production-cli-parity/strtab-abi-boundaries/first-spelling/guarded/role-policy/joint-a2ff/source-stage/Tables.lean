import Names
open Patchelf.Elf.ClassView
namespace FirstStage

private theorem collect (xs : List Nat) (init : Array α)
    (step : Nat → Array α → Except String (ForInStep (Array α))) (row : Nat → α)
    (ok : ∀ i ∈ xs, ∀ acc, step i acc = .ok (.yield (acc.push (row i)))) :
    forIn xs init step = .ok (init ++ (xs.map row).toArray) := by
  induction xs generalizing init with
  | nil => simp [pure, Except.pure]
  | cons a as ih =>
    simp only [List.forIn_cons,ok a (by simp) init,Bind.bind,Except.bind]
    rw [ih _ (fun i mem => ok i (by simp [mem]))]
    congr 1
    apply Array.toList_inj.mp
    simp

def programRow (f : Format) (p : Format → Nat → Slot → Nat) (po ps i : Nat) : Segment :=
  let at_ := po+i*ps
  let u := p f at_
  let flags := f.program.locate .flags at_
  ⟨u .kind,⟨u .offset,u .fileSize⟩,u .flags,flags.pos+f.digit flags.len 0⟩

def sectionRow (f : Format) (s : Format → Nat → Slot → Nat) (so ss i : Nat) : Section :=
  let u := s f (so+i*ss)
  ⟨u .name,u .kind,⟨u .offset,u .fileSize⟩,u .address,u .link⟩

def rows (n : Nat) (r : Nat → α) := ((List.range' 0 n).map r).toArray

theorem readTables (hdr : ByteArray) (length : Nat) (p s : Format → Nat → Slot → Nat)
    (f : Format) (fmt : identify hdr = .ok f) :
    let read := f.field hdr f.header 0
    let po := read .phoff; let pn := read .phnum; let ps := read .phentsize
    let so := read .shoff; let sn := read .shnum; let ss := read .shentsize
    let ns := read .shstrndx
    let sections := rows sn (sectionRow f s so ss)
    f.header.size ≤ hdr.size → (read .kind = 2 ∨ read .kind = 3) →
    po + pn*ps ≤ length → so + sn*ss ≤ length →
    ps = f.program.size → ss = f.sectionTable.size → ns < sn →
    read .version = 1 → read .ehsize = f.header.size →
    (∀ i < sn, let row := sectionRow f s so ss i; row.kind = 8 ∨ row.file.within length = true) →
    (∀ i (hi : i < sections.size), 0 < i → sections[i].name ≠ 0 →
      sections[i].name < (if ns == 0 then 0 else ((sections[ns]?).map (·.file.len)).getD 0)) →
    viewTables hdr length p s = .ok
      ⟨f,read .kind,ns,⟨0,f.header.size⟩,⟨po,pn*ps⟩,⟨so,sn*ss⟩,sections,rows pn (programRow f p po ps)⟩ := by
  intro read po pn ps so sn ss ns sections hd obj pl sl psz ssz named version eh bound names
  unfold viewTables
  simp only [fmt,Bind.bind,Except.bind]
  dsimp only [read,po,pn,ps,so,sn,ss,ns] at hd obj pl sl psz ssz named version eh
  rw [psz] at pl
  rw [ssz] at sl
  simp [hd,obj,pl,sl,psz,ssz,named,version,eh,pure,Except.pure]
  rw [←psz,←ssz]
  rw [collect (List.range' 0 pn) #[] _ (programRow f p po ps) (by intros; rfl)]
  rw [collect (List.range' 0 sn) #[] _ (sectionRow f s so ss) (by
    intro i m acc
    have valid := bound i (by simpa using m)
    dsimp only [sectionRow] at valid
    rw [if_pos valid]; rfl)]
  simp only [Array.empty_append]
  have okNames := names_bound sections ns (·.file.len) (·.name) names
  dsimp only [sections,rows,ns,read] at okNames
  rw [okNames]
  rfl
end FirstStage
#print axioms FirstStage.readTables
