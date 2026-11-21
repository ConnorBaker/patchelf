import GroupedConstruction
open Patchelf Elf ClassView StoredNeeded CLI ClassLiteral GroupDispatch I386Process
namespace PathlessAdmission
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
local instance : ReflBEq ByteSlice where
  rfl := by intro x; change x.beq x=true; simp [ByteSlice.beq]

private theorem noPlan (src : ByteArray) (tag page : Nat) :
    ¬ Nonempty (PoolAppend.Direct.Plan src ByteArray.empty tag page) := by
  rintro ⟨p⟩
  have := p.prepared.profile.2.2.2.1
  contradiction

private theorem directMiss (src : ByteArray) (tag page : Nat) :
    ∃ e, PoolAppend.Direct.construct src ByteArray.empty tag page=.error e := by
  unfold PoolAppend.Direct.construct
  cases h : PoolAppend.Direct.prepare src ByteArray.empty tag page with
  | error e => exact ⟨e,rfl⟩
  | ok p => exact False.elim (noPlan src tag page ⟨p⟩)

private theorem roomMiss (src : ByteArray) (tag page : Nat) :
    ∃ e, directWithRoom src ByteArray.empty tag page=.error e := by
  obtain ⟨e,miss⟩ := directMiss src tag page
  unfold directWithRoom
  simp only [miss]
  split
  · rename_i mid _
    obtain ⟨e,h⟩ := directMiss mid tag page
    exact ⟨e, by simp [h,bind,Except.bind]⟩
  · exact ⟨e,rfl⟩

theorem mainCommand_empty (src : ByteArray) (linux force : Bool) :
    ∃ e, I386Construction.mainCommand src "" linux force=.error e := by
  unfold I386Construction.mainCommand
  cases h : I386Construction.qualifiedChoice src "".toUTF8 force (if linux then 3 else 0) with
  | error e => exact ⟨e,rfl⟩
  | ok r =>
    obtain ⟨m⟩ := r.property
    obtain ⟨e,h⟩ := roomMiss m.staged (if force then 15 else 29) 4096
    have impossible := m.choice
    change directWithRoom _ ByteArray.empty _ _ = .ok _ at impossible
    rw [h] at impossible
    contradiction

/-- Every observation refers to the original input. The pathless sections and
    each registered dynamic role are selected from that file; no spare row is needed. -/
structure Family (src : ByteArray) (code : UInt8) where
  v : View
  seen : view src=.ok v
  narrow : v.format.wide=false
  elf32 : src[4]?=some 1
  little : src[5]?=some 1
  machine : (Format.mk false (src[5]? == some 2)).field src
    (Format.mk false (src[5]? == some 2)).header 0 .machine=3
  abi : src[7]?=some code
  dyn : ClassView.Section
  pool : ClassView.Section
  sd : v.section src ".dynamic"=.ok dyn
  sp : v.section src ".dynstr"=.ok pool
  owner : ∃ i, uniqueIndex v.sections (·==pool) "dynamic string pool"=.ok i
  nocache : (v.section src ".note.nixos.ldcache").isOk=false
  refs : StringRefs
  linked : v.dynamicStrings src=.ok refs
  pathless : refs.any (fun r => r.1==15 || r.1==29)=false
  roles : List StringRefs
  enrolled : v.stringRoles src pathStringTag=.ok roles
  noPaths : ∀ r∈roles, (observePathRole r).paths=#[]
  objects : ∃ a, i386PathObjects src=.ok a
  imports : ∃ a, i386Imports src=.ok a
  payloads : ∃ a, osPathPayloads src=.ok a

attribute [local irreducible] uniqueIndex View.section View.dynamicStrings view
set_option linter.unusedSimpArgs false
private theorem okBind (a : α) (k : α → Except ε β) : ((Except.ok a : Except ε α) >>= k)=k a := rfl
private theorem setter (h : Family src code) (f : Bool) :
    setClassPath src ByteArray.empty f none 4096 false=.ok src := by
  obtain ⟨_,hi⟩ := h.owner
  apply PoolAppend.set_pathless h.seen h.narrow h.linked h.pathless
  unfold insertDynamicString
  rw [h.seen,okBind,h.sd,okBind,h.sp,okBind,hi,okBind,h.linked,okBind]
  rw [h.pathless,h.nocache]
  cases f <;> rfl

private theorem roleCheck (h : Family src code) (f : Bool) :
    checkPathStringRoles src src (some (if f then 15 else 29, ByteArray.empty)) [] pathStringTag=.ok () := by
  have same : h.roles.map observePathRole = h.roles.map
      (PathRoleValue.request (some (if f then 15 else 29,ByteArray.empty)) [] ∘ observePathRole) := by
    apply List.map_congr_left
    intro r mem
    have hb := h.noPaths r mem
    generalize hr : observePathRole r = val at hb ⊢
    cases val
    simp_all [PathRoleValue.request,Function.comp_def,hr] <;> rfl
  unfold checkPathStringRoles
  simp only [h.elf32,h.little,beq_self_eq_true,bne,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,if_false,h.seen,bind,Except.bind,pure,Except.pure]
  split <;> simp [h.enrolled,(checker_iff ..).2 same]

private theorem ioOk (a : α) : IO.ofExcept (.ok a : Except String α)=pure a := rfl
private theorem ioBind (a : α) (k : α → IO β) : ((pure a : IO α) >>= k)=k a := rfl

attribute [local irreducible] directWithRoom setClassPath cachePublication publishFlagFile
theorem originalAction {abi : OsAbi} (h : Family src abi.encode) (n : Names "" dest file)
    (parse : flagAbi name = pure abi) (plain : name.startsWith "@"=false)
    (clean : name.contains '�'=false) (force order : Bool) : Action src src "" name dest file force order := by
  apply mainAction n plain clean order force src _
  intro dbg w u read
  rw [classEntry _ _ _ _ _ _ _ _ _ _ _ read h.elf32 h.little h.machine]
  let a := ordered order ByteArray.empty name dest force #[file]
  have flags : a.has "--print-os-abi"=false ∧ a.has "--print-rpath"=false ∧
      a.has "--no-clobber-old-sections"=false := by cases order <;> cases force <;> exact ⟨rfl,rfl,rfl⟩
  have fixed : setClassOsAbi h.v src abi.encode=.ok src := by
    have x : src[7]! = abi.encode := by
      have := h.abi
      obtain ⟨hi,hv⟩ := getElem?_eq_some_iff.mp this
      simpa [getElem!_pos,hi] using hv
    simp [setClassOsAbi,x,pure,Except.pure]
  obtain ⟨e,miss⟩ := roomMiss src (if force then 15 else 29) 4096
  obtain ⟨_,obj⟩ := h.objects
  obtain ⟨imports,imp⟩ := h.imports
  have sameImports : (imports==imports)=true := by
    have g := ImportPlacement.guard_of_reads imp imp
    cases x : imports==imports <;> simp_all [ImportPlacement.Guard,imp,need,bind,Except.bind,pure,Except.pure]
  obtain ⟨_,os⟩ := h.payloads
  change classOsAbiPath true a _ _ _ src ByteArray.empty name u=_
  unfold classOsAbiPath
  dsimp only [opts,options] at *
  simp only [h.seen,ioOk,ioBind,flags.1,flags.2.1,flags.2.2,Bool.false_eq_true,
    if_false,parse,fixed,Option.getD_none,Bool.not_false,Bool.true_and,ite_true,if_true]
  erw [miss]
  have keep : retainRuntimeRelocations src src=.ok () := by
    simp [retainRuntimeRelocations,pure,Except.pure]
  simp only [setter h force,ioOk,ioBind]
  change (IO.ofExcept (do
    let x ← cachePublication src src (fun _ => .error "")
    need (x[7]? == some abi.encode) "path changes the requested OS ABI"
    need ((← i386PathObjects src) == (← i386PathObjects x)) "OS ABI and path edit changes an i386 object value"
    retainRuntimeRelocations src x
    need ((← i386Imports src) == (← i386Imports x)) "path edit changes an i386 version requirement or relocated import"
    pure x) >>= fun x => publishFlagFile _ _ _ src x (enrolled := pathStringTag)) u = _
  simp only [cache (Or.inl rfl : src=src ∨ _),obj,imp,sameImports,h.abi,
    beq_self_eq_true,keep,need,if_true,pure,Except.pure,bind,Except.bind,ioOk,ioBind]
  change publishFlagFile _ _ _ src src none pathStringTag u = _
  apply congrFun (publish _ _ _ _ _ _ _ _ _ h.elf32 os os _ (PoolAppend.names_of_class h.seen h.elf32) (roleCheck h force)) u
  exact beq_self_eq_true _
end PathlessAdmission
#print axioms PathlessAdmission.mainCommand_empty
#print axioms PathlessAdmission.originalAction
