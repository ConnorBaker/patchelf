import MappedOriginal
import MipsSymbolPlan
import MipsVersionRole
open Patchelf Elf ClassView Fields Fields.Columns StoredNeeded MappedRequirements
open VersionSupport.PoolRecords
namespace Fields.VersionGrowth
def confirm (P : Prop) [Decidable P] (err : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error err
def readOk (x : Except String α) : Except String {v // x=.ok v} :=
  match x with | .error e => throw e | .ok v => return ⟨v,rfl⟩

private def nonpaths (r : Role) := r.strings.filter (fun (k,_) => !pathTag k)
abbrev roleKey (r : Role) := (nonpaths r, r.requirements.map entryKey, r.definitions,
  r.symbols, !(r.dynamic.2.any (·.1 == 0x6ffffffc)))

theorem group_eq {as bs : List Role} (f : Format) (h : as.map roleKey=bs.map roleKey) :
    (as.map nonpaths,rolesMeaning f as [])=(bs.map nonpaths,rolesMeaning f bs []) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have eq := List.cons.inj h
      have tail := ih eq.2
      have head := eq.1
      simp only [roleKey,Prod.mk.injEq] at head
      obtain ⟨strings,req,defs,symbols,active⟩ := head
      change (as.map nonpaths,rolesMeaning f as [])=(bs.map nonpaths,rolesMeaning f bs []) at tail
      simp only [rolesMeaning,meaning,MappedDefinitions.meaning,Prod.mk.injEq] at tail ⊢
      obtain ⟨names,dem,ds,sym,ix⟩ := tail
      have aKeys : a.requirements.map (fun e => (rename [] e.provider,e.requirement))=
                   b.requirements.map (fun e => (rename [] e.provider,e.requirement)) := by
        change a.requirements.map entryKey=b.requirements.map entryKey
        exact req
      have slots : a.requirements.map (fun e => (e.provider,e.requirement.2))=
                   b.requirements.map (fun e => (e.provider,e.requirement.2)) := by
        simpa only [List.map_map,Function.comp_def,entryKey] using congrArg (List.map (fun x => (x.1,x.2.2))) req
      simp only [List.map_cons,strings,names,aKeys,dem,defs,ds,symbols,sym,slots,active,ix,and_self]

private instance : DecidableEq Span := fun ⟨a,b⟩ ⟨c,d⟩ => if h : a=c ∧ b=d then isTrue (by rcases h with ⟨rfl,rfl⟩; rfl) else isFalse (by rintro ⟨⟩; exact h ⟨rfl,rfl⟩)
deriving instance DecidableEq for MappedVersym.Lookup
deriving instance DecidableEq for MappedVersym.Role

/-- Reuse the input reader's actual role without carrying its original pool pointer
into its public meaning. The source-side tests concern raw symbol/hash/version data
and the selected names, before VersionReference.bindings runs. -/
def pairedRole (src : ByteArray) (ov cv : View) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry cv p m es) (fmt : ov.format=p.format)
    (oldPages pages : List LoadPages) (o root : Nat) (d : Span) (rows : Array Row)
    (hr : RowProfile p m es d rows) {dy pi di : Fin (projected cv p es).segments.size}
    (hd : Direct cv p m es d rows dy pi di) (decl : Patchelf.Research.MipsGrowth.plannedExtents cv p es=#[⟨progs cv p es dy .address,d.len⟩])
    (dynamicOrigin : pageOrigin pages ⟨progs cv p es dy .address,d.len⟩=some d.pos)
    (poolOrigin : pageOrigin pages ⟨m.addr,m.file.len⟩=some m.file.pos)
    (canonical : root=(projected cv p es).pht.pos) (symScope : SysvVersioned rows)
    (base : Nat) (needRoot : rows.filter (·.1 == 0x6ffffffe)=#[(0x6ffffffe,base)])
    (noDefs : rows.filter (·.1 == 0x6ffffffc)=#[]) :
    Except String {roles : Role × Role // readRole ov src oldPages o=.ok roles.1 ∧
      (∀ out, p.emit=.ok out → readRole (projected cv p es) out pages root=.ok roles.2) ∧ roleKey roles.1=roleKey roles.2} := do
  let w := projected cv p es
  let ⟨(ova,orows),odynamic⟩ ← readOk (ov.mappedDynamic src oldPages o)
  let ⟨op,opool⟩ ← readOk (ov.mappedPool src oldPages orows)
  let ⟨ob,_⟩ ← readOk (dynamicValue orows 0x6ffffffe "GNU requirement root" "missing VERNEED")
  let ⟨fields⟩ ← confirm (orows.filter (·.1 == 0x6ffffffe)=#[(0x6ffffffe,ob)] ∧
    orows.filter (·.1 == 0x6ffffffc)=#[] ∧ orows.any (·.1 == 0x6ffffffc)=rows.any (·.1 == 0x6ffffffc)) "mismatched version roots"
  let a : Image := ⟨ov,src,oldPages,⟨op.2⟩,ob⟩
  let b : Image := ⟨w,p.staged,pages,⟨m.payload⟩,base⟩
  let ⟨(xs,ys),oldWalk,newWalk,keys⟩ ← originalChain a b fmt.symm
  let ⟨oe,oc⟩ ← readOk (readChain ov src oldPages ⟨op.2⟩ ob)
  let ⟨pack,cert⟩ ← readOk (mappedPlan p m es hp w pages base)
  let ⟨syms,sp⟩ ← readOk (symbolPlan cv p m es pages (progs cv p es dy .address) rows)
  let ⟨osym,so⟩ ← readOk (MappedVersym.observeRows ov src oldPages ova orows op.2)
  let ⟨symbolCells⟩ ← confirm (osym=syms) "different selected symbol cells, hash, names or VERSYM halves"
  let ⟨refs,names⟩ ← readOk (refStrings m.payload rows)
  let ⟨orefs,oldNames⟩ ← readOk (refStrings op.2 orows)
  let ⟨strs⟩ ← confirm (orefs.filter (fun (k,_) => !pathTag k)=refs.filter (fun (k,_) => !pathTag k))
    "different nonpath dynamic names"
  let oldR : Role := ⟨o,(ova,orows),op,orefs,oe,osym,[]⟩
  let newR : Role := ⟨root,(progs cv p es dy .address,rows),(m.addr,m.payload),refs,pack.val,syms,[]⟩
  return ⟨(oldR,newR),by
    have atOld : atRows ov src oldPages orows op.2=.ok oe := by unfold atRows;rw [fields.1];exact oc
    have defs : MappedDefinitions.atRows ov src oldPages orows op.2=.ok [] := by unfold MappedDefinitions.atRows; rw [fields.2.1]; rfl
    simp only [readRole,odynamic,opool,oldNames,atOld,so,defs,bind,Except.bind,pure,Except.pure,oldR],by
    intro out em
    have actual := readRole_after_plan cv p m es hp g em d rows hr hd pages root base canonical decl dynamicOrigin poolOrigin needRoot noDefs cert names
    have sym := symbolPlan_ok cv p m es hp g em pages (progs cv p es dy .address) rows symScope sp
    rw [actual]; dsimp only; rw [sym]; rfl,by
    have eqKeys := (chainKeys a oldWalk oc).trans (keys.trans (plannedKeys p m es hp w pages base newWalk cert).symm)
    simp only [roleKey,oldR,newR,nonpaths,strs,eqKeys,symbolCells,fields.2.2]⟩
end Fields.VersionGrowth
#print axioms Fields.VersionGrowth.pairedRole
