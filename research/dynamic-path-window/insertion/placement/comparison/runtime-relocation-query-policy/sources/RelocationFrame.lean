import TypedRuntimeRoles
import RuntimeSymbolBranches
namespace ElfDenotation.RelocationNames
open Growth Growth.FormatSpec ScalarDescriptionProbe RuntimeSymbolBindings
open TypedRelocations
example : @RuntimeRoles.runtimeHeader = @NameOnly.RuntimeCore.runtimeHeader := rfl
example : @RuntimeRoles.readPrograms = @NameOnly.RuntimeCore.readPrograms := rfl
theorem prefix_eq (file : Buffer) (o : ByteOrder) (offset fuel : Nat) :
    RuntimeRoles.dynamicPrefix file o offset fuel = NameOnly.RuntimeCore.dynamicPrefix file o offset fuel := by
  induction fuel generalizing offset with
  | zero => rfl
  | succ fuel ih => simp only [RuntimeRoles.dynamicPrefix,NameOnly.RuntimeCore.dynamicPrefix,ih]

theorem dynamic_eq (file : Buffer) (o : ByteOrder) (ps : List RuntimeRoles.Program)
    (owner : RuntimeRoles.Program) (selected : ps.filter (fun p => p.kind.val == 2) = [owner]) :
    RuntimeRoles.readDynamic file o ps = NameOnly.RuntimeCore.readDynamic file o ps := by
  simp only [RuntimeRoles.readDynamic,NameOnly.RuntimeCore.readDynamic,selected,pure_bind]
  congr 1
  funext _
  congr 1
  funext _
  simp only [RuntimeRoles.mapExtent,NameOnly.RuntimeCore.mapExtent,
    RuntimeRoles.segments,NameOnly.RuntimeCore.segments]
  split
  · simp only [bind_assoc]
    congr 1
    funext offset
    split <;> (try simp only [pure_bind])
    · congr 1
      funext _
      exact prefix_eq ..
    · rfl
  · rfl

/-- Runtime role capture consumes exactly the same source header/PHT/DYNAMIC
as the existing symbol/path caller, then discovers actual mapped relocation bytes. -/
theorem input_stages (hit : readInput file = .ok input) :
    RuntimeRoles.runtimeHeader file = .ok (input.order,input.header) ∧
    RuntimeRoles.readPrograms file input.order input.header = .ok input.programs ∧
    RuntimeRoles.readDynamic file input.order input.programs = .ok input.rows := by
  unfold readInput at hit
  cases hh : NameOnly.RuntimeCore.runtimeHeader file with
  | error err => simp [hh,Bind.bind,Except.bind] at hit
  | ok pair =>
    rcases pair with ⟨o,h⟩
    cases hp : NameOnly.RuntimeCore.readPrograms file o h with
    | error err => simp [hh,hp,Bind.bind,Except.bind] at hit
    | ok programs =>
      simp only [hh,hp,Bind.bind,Except.bind] at hit
      split at hit
      · rename_i owner selected
        cases hd : NameOnly.RuntimeCore.readDynamic file o programs with
        | error err => simp [hd] at hit
        | ok rows =>
          simp only [hd] at hit
          cases hit
          exact ⟨hh,hp,(dynamic_eq file o programs owner selected).trans hd⟩
      · contradiction

 theorem map_complete (e : RuntimeRoles.Extent file programs) :
    RuntimeRoles.mapExtent file programs e.address e.size = .ok e := by
  simp only [RuntimeRoles.mapExtent,dite_eq_left e.noWrap,
    SharedLoadGeometry.attach_ok _ e.mapping,Bind.bind,Except.bind]
  simp only [dite_eq_left e.fits,Pure.pure,Except.pure]

 theorem readRange_frame (r : RuntimeRoles.Range src order programs role)
    (sameSize : dst.size=src.size)
    (same : ∀ i : Fin r.extent.size, dst.byte (r.extent.offset+i.val)=src.byte (r.extent.offset+i.val)) :
    ∃ fresh : RuntimeRoles.Range dst order programs role,
      RuntimeRoles.readRange dst order programs role r.extent.address r.extent.size = .ok fresh ∧ fresh.rows=r.rows := by
  let e : RuntimeRoles.Extent dst programs := ⟨r.extent.address,r.extent.offset,r.extent.size,
    r.extent.noWrap,r.extent.mapping,by rw [sameSize];exact r.extent.fits⟩
  have bytes : RuntimeRoles.extentBytes e = RuntimeRoles.extentBytes r.extent := by
    unfold RuntimeRoles.extentBytes
    congr 1
    funext i
    have h := same i
    have srcFits := r.extent.fits
    have idx : i.val < r.extent.size := i.isLt
    simpa only [Field.getBytes,Field.index,Buffer.byte,e,
      dite_eq_left (show r.extent.offset+i.val < dst.size by omega),
      dite_eq_left (show r.extent.offset+i.val < src.size by omega)] using h
  let fresh : RuntimeRoles.Range dst order programs role := ⟨e,r.rows,by rw [bytes];exact r.decoded⟩
  refine ⟨fresh,?_,rfl⟩
  have mapped : RuntimeRoles.mapExtent dst programs r.extent.address r.extent.size = .ok e := map_complete e
  simp only [RuntimeRoles.readRange,mapped,Bind.bind,Except.bind]
  have decoded : Table.decode order .rela (RuntimeRoles.extentBytes e) = some r.rows := by rw [bytes];exact r.decoded
  split
  · rename_i h
    rw [decoded] at h
    contradiction
  · rename_i rows h
    have eq := Option.some.inj (h.symm.trans decoded)
    subst rows
    rfl

/-- Proof factoring of the existing two role branches, not another byte decoder. -/
def roleRead (src : Buffer) (order : ByteOrder) (programs : List RuntimeRoles.Program)
    (entries : List RuntimeRoles.Dynamic) (role : RuntimeRoles.Role)
    (a s k expected : Nat) (bad incomplete : String) :
    Except String (Option (RuntimeRoles.Range src order programs role)) := do
  let address ← RuntimeRoles.selector entries a
  let size ← RuntimeRoles.selector entries s
  let kind ← RuntimeRoles.selector entries k
  match address,size,kind with
  | none,none,none => return none
  | some address,some size,some kind => do
    require (kind == expected) bad
    some <$> RuntimeRoles.readRange src order programs role address size
  | _,_,_ => throw incomplete

theorem discover_factored : RuntimeRoles.discover src order programs entries = (do
    let main ← roleRead src order programs entries .main 7 8 9 24
      "DT_RELAENT outside ELF64 RELA profile" "incomplete main RELA role"
    let plt ← roleRead src order programs entries .plt 23 2 20 7
      "JMPREL outside RELA runtime profile" "incomplete PLT relocation role"
    return (main,plt)) := by
  simp only [RuntimeRoles.discover,roleRead,width,bind_assoc,pure_bind]
  congr 1
  funext a
  congr 1
  funext s
  congr 1
  funext k
  cases a <;> cases s <;> cases k <;> simp only [bind_assoc,pure_bind]
  all_goals
    simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Functor.map,Except.map]
    repeat' first | (solve | simp_all) | split

def optionRows (r : Option (RuntimeRoles.Range src order programs role)) := r.toList.flatMap (fun x => x.rows)

theorem readRange_fields {addr width : Nat} (hit : RuntimeRoles.readRange src order programs role addr width = .ok r) :
    r.extent.address = addr ∧ r.extent.size = width := by
  unfold RuntimeRoles.readRange at hit
  cases mapped : RuntimeRoles.mapExtent src programs addr width with
  | error err => simp [mapped,Bind.bind,Except.bind] at hit
  | ok e =>
    simp only [mapped,Bind.bind,Except.bind] at hit
    split at hit
    · contradiction
    · cases hit
      unfold RuntimeRoles.mapExtent at mapped
      split at mapped
      · cases attached : MonadAttach.attach (ElfDenotation.mapped (RuntimeRoles.segments programs) addr width) with
        | error err => simp [attached,Bind.bind,Except.bind] at mapped
        | ok offset =>
          simp only [attached,Bind.bind,Except.bind] at mapped
          split at mapped
          · cases mapped;exact ⟨rfl,rfl⟩
          · contradiction
      · contradiction

def roleGeometry (rs : Option (RuntimeRoles.Range src order ps role)) :=
  rs.map fun r => (r.extent.address,r.extent.size,r.rows)

theorem roleRead_transport
    (hit : roleRead src order programs entries role a s k expected bad incomplete = .ok old)
    (selA : RuntimeRoles.selector next a = RuntimeRoles.selector entries a)
    (selS : RuntimeRoles.selector next s = RuntimeRoles.selector entries s)
    (selK : RuntimeRoles.selector next k = RuntimeRoles.selector entries k)
    (transport : ∀ r, old = some r →
      ∃ fresh, RuntimeRoles.readRange dst order newPrograms role r.extent.address r.extent.size = .ok fresh ∧ fresh.rows = r.rows) :
    ∃ fresh, roleRead dst order newPrograms next role a s k expected bad incomplete = .ok fresh ∧
      roleGeometry fresh = roleGeometry old := by
  unfold roleRead at hit ⊢
  rw [selA,selS,selK]
  cases ha : RuntimeRoles.selector entries a with
  | error err => simp [ha,Bind.bind,Except.bind] at hit
  | ok address =>
    cases hs : RuntimeRoles.selector entries s with
    | error err => simp [ha,hs,Bind.bind,Except.bind] at hit
    | ok size =>
      cases hk : RuntimeRoles.selector entries k with
      | error err => simp [ha,hs,hk,Bind.bind,Except.bind] at hit
      | ok entry =>
        simp only [ha,hs,hk,Bind.bind,Except.bind] at hit ⊢
        cases address <;> cases size <;> cases entry <;> simp only [] at hit ⊢
        all_goals try { cases hit }
        · exact ⟨none,rfl,by cases hit; rfl⟩
        · rename_i addr width kind
          cases guard : (require (kind == expected) bad : Except String Unit) with
          | error err => simp [guard] at hit
          | ok u =>
            cases u
            simp only [guard] at hit ⊢
            cases rd : RuntimeRoles.readRange src order programs role addr width with
            | error err => simp [rd,Functor.map,Except.map] at hit
            | ok r =>
              have same : some r = old := by simpa [rd,Functor.map,Except.map] using hit
              obtain ⟨fresh,read,rows⟩ := transport r same.symm
              have positions := readRange_fields read
              have addresses := readRange_fields rd
              rw [addresses.1,addresses.2] at read
              refine ⟨some fresh,?_,?_⟩
              · simp [read,Functor.map,Except.map]
              · rw [←same];simp [roleGeometry,positions.1,positions.2,rows]
theorem roleRead_frame
    (hit : roleRead src order programs entries role a s k expected bad incomplete = .ok old)
    (sameSize : dst.size=src.size)
    (selA : RuntimeRoles.selector next a = RuntimeRoles.selector entries a)
    (selS : RuntimeRoles.selector next s = RuntimeRoles.selector entries s)
    (selK : RuntimeRoles.selector next k = RuntimeRoles.selector entries k)
    (frame : ∀ r, old = some r → ∀ i : Fin r.extent.size,
      dst.byte (r.extent.offset+i.val)=src.byte (r.extent.offset+i.val)) :
    ∃ fresh, roleRead dst order programs next role a s k expected bad incomplete = .ok fresh ∧
      optionRows fresh=optionRows old := by
  obtain ⟨fresh,read,geometry⟩ := roleRead_transport hit selA selS selK
    (fun r eq => readRange_frame r sameSize (frame r eq))
  refine ⟨fresh,read,?_⟩
  cases fresh <;> cases old <;> simp_all [roleGeometry,optionRows]
end ElfDenotation.RelocationNames
