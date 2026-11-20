import AllWindows
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace FirstStage
structure SectionOwnership (v : View) (dyn pool sym : ClassView.Section) : Prop where
  dynKind : dyn.kind = 6
  poolKind : pool.kind = 3
  symKind : sym.kind = 11
  link : v.sections[dyn.link]? = some pool
  same : dyn.link = sym.link
  separate : (v.names != dyn.link) = true
  covered : v.sections.all (fun s => s.link != dyn.link || s == dyn || s == sym) = true

theorem noRuntime (out : ByteArray) (v : View) (dyn pool sym : ClassView.Section)
    (m : Bool) (path : ByteArray) (hash p s n : UInt64) (worlds : List (List LoadPages))
    (viewOK : view out = .ok v) (arch : v.objType = 3) (fmt : v.format = little)
    (machine : little.read out 18 2 = 183)
    (dn : v.section out ".dynamic" = .ok dyn) (pn : v.section out ".dynstr" = .ok pool)
    (sn : v.section out ".dynsym" = .ok sym) (owners : SectionOwnership v dyn pool sym)
    (pb : pool.file.within out.size = true) (wf : (StringTable.mk (pool.file.bytes out)).AbiWellFormed)
    (wire : little.rows out dyn.file = .ok ((wirePrefix (five hash p s) m n).map pair))
    (refs : v.dynamicStrings out = .ok #[(pathCode m,path)])
    (poolAddr : p.toNat = pool.addr) (symAddr : s.toNat = sym.addr)
    (stride : sym.file.len = little.symbol.size) (sb : sym.file.within out.size = true)
    (zero : (sym.file.bytes out).data.all (· == 0) = true)
    (pages : checkedPages v (fun i => little.field out little.program (v.phBase i)) = .ok worlds)
    (absent : v.segments.any (·.kind == 2) = false) :
    firstPathMeaning out (some (pathCode m,path)) = .ok (false,#[]) := by
  let a := (wirePrefix (five hash p s) m n).map pair
  obtain ⟨policy,coord5,coord6,coord11,hashes⟩ := fiveMean hash p s n m
  dsimp only [policyOf] at policy
  dsimp only [hashesOf] at hashes
  dsimp only [firstCoord] at coord5 coord6 coord11
  rw [poolAddr] at coord5
  rw [symAddr] at coord6
  letI : ReflBEq ByteArray := ⟨fun {a} => show (a.data == a.data) = true from BEq.rfl⟩
  have boolNeed (message : String) : need true message = .ok () := rfl
  have links : (v.sections[dyn.link]? == some pool) = true := by rw [owners.link]; exact BEq.rfl
  have sharing : (dyn.link == sym.link) = true := by rw [owners.same]; exact BEq.rfl
  unfold firstPathMeaning
  simp only [viewOK,Bind.bind,Except.bind,arch,fmt,machine,dn,pn,sn,owners.dynKind,owners.poolKind,
    pb,owners.symKind,links,sharing,owners.separate,owners.covered,wf,wire,refs,coord5,coord6,coord11,
    stride,sb,zero,hashes,pages,absent,Option.any_some,Option.toList_some,
    beq_self_eq_true,Bool.and_true,Bool.not_false,
    decide_true,if_true,boolNeed,policy,pure,Except.pure]
  simp [need,pure,Except.pure]
end FirstStage
#print axioms FirstStage.noRuntime
