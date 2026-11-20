import TracedPathContext
import TracedRuntimeFacts
namespace ElfDenotation.TracedPath
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SymbolObservation
open NameOnly.RuntimeCore RuntimeSymbolBindings RuntimeTrailingRemoval SharedDynamicFormat DirectSpecification

def RemoveEffect (src dst : Buffer) : Prop := ∃ before, observe src = .ok before ∧
  observe dst = .ok (([],before.1.2),before.2)

private theorem selector_kept (rows : List NameOnly.RuntimeCore.Dynamic) (tag : Nat) (noR : tag ≠ 15) (noRun : tag ≠ 29) :
    selector (rows.filter retained) tag = selector rows tag := by
  unfold selector
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro row _
  by_cases h : row.1.val = tag <;> simp [retained,h,noR,noRun]

private def ref (e : Entry) := e.text.map (e.row.1.val, ·)

private theorem references_read (rd : runtime file = .ok p) :
    RunpathChoice.references file = .ok (p.entries.filterMap ref) := by
  unfold runtime at rd
  cases hh : runtimeHeader file with
  | error e => simp [hh,Bind.bind,Except.bind] at rd
  | ok pair =>
    obtain ⟨o,h⟩ := pair
    cases ps : readPrograms file o h with
    | error e => simp [hh,ps,Bind.bind,Except.bind] at rd
    | ok programs =>
      simp only [hh,ps,Bind.bind,Except.bind] at rd
      have entries := runtimeEntries_of_reads hh ps rd
      simp only [RunpathChoice.references,entries,Except.map,List.filterMap_map]
      rfl

private theorem removed_refs (es : List Entry) :
    (es.filter (retained ·.row)).filterMap ref =
      (es.filterMap ref).filter (fun r => !RunpathChoice.isPath r) := by
  rw [List.filterMap_filter,List.filter_filterMap]
  congr 1
  funext e
  cases txt : e.text <;> by_cases h : e.row.1.val = 15 <;> by_cases j : e.row.1.val = 29 <;>
    simp [Option.filter,ref,txt,retained,RunpathChoice.isPath,h,j]

structure Plan (src : Buffer) where
  context : Context src
  payload : Payload
  kept : List NameOnly.RuntimeCore.Dynamic
  last : NameOnly.RuntimeCore.Dynamic
  decoded : decode owners src context.runtime.order context.runtime.programs = .ok payload
  resources : Resources src context.runtime.header context.runtime.owner payload kept last
  safe : Safe context (context.runtime.owner.offset.val+kept.length*16) 8

def qualify (src : Buffer) : Except String (Plan src) := do
  let c ← capture src
  let ⟨p,de⟩ ← MonadAttach.attach (decode owners src c.runtime.order c.runtime.programs)
  let last::reversed := p.rows.reverse | throw "expected trailing path"
  if g : Resources src c.runtime.header c.runtime.owner p reversed.reverse last then
    if safe : Safe c (c.runtime.owner.offset.val+reversed.length*16) 8 then
      return ⟨c,p,reversed.reverse,last,de,g,by simpa only [List.length_reverse] using safe⟩
    else throw "trailing tag overlaps recorded interpretation"
  else throw "expected source-qualified trailing path"

theorem qualify_of_plan (p : Plan src) : qualify src = .ok p := by
  cases p with
  | mk c payload kept last de g safe =>
    simp only [qualify,capture_source c,SharedLoadGeometry.attach_ok _ de,Bind.bind,Except.bind,g.rows,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      List.reverse_reverse,List.length_reverse,g,safe,↓reduceDIte,Pure.pure,Except.pure]

theorem Plan.success (p : Plan src) : ∃ dst, RuntimeTrailingRemoval.remove src = .ok dst ∧ RemoveEffect src dst := by
  let c := p.context
  obtain ⟨head,ps,chosen,dy⟩ := stages c.inputRead
  obtain ⟨dst,output,sz,old,new,frame⟩ := remove_useful head ps p.decoded chosen p.resources
  obtain ⟨hd,pr⟩ := headerTables c.inputRead sz p.resources.headerFits p.resources.header p.resources.pht frame
  have rows := Except.ok.inj ((decode_sound owners p.decoded).1.symm.trans dy)
  have input := input_of_runtime c.inputRead hd pr rows new
  obtain ⟨fresh,_,_,_,cells,_⟩ := c.transport sz input
    (by simpa [updated,RuntimeSymbolSelection.address,selector_kept _ 6 (by decide) (by decide)] using c.addressRead)
    (by simpa [updated,RuntimeSymbolSelection.check,sz,selector_kept _ 11 (by decide) (by decide),
      selector_kept _ 5 (by decide) (by decide),selector_kept _ 10 (by decide) (by decide)] using c.associated)
    (fun i hi => frame i (p.safe i hi))
  have sourceRefs := references_read old
  have targetRefs := references_read new
  simp only [removed_refs] at targetRefs
  let rs := p.payload.entries.filterMap ref
  refine ⟨dst,output,((rs.filter RunpathChoice.isPath,rs.filter (fun r => !RunpathChoice.isPath r)),
    c.cells.map Cell.semanticName),?_,?_⟩
  · simp only [rs,observe,RunpathChoice.observe,sourceRefs,c.names,Bind.bind,Except.bind,
      Except.map,Pure.pure,Except.pure]
  · simp [rs,observe,RunpathChoice.observe,targetRefs,fresh.names,cells,Bind.bind,Except.bind,
      Except.map,Pure.pure,Except.pure,List.filter_filter]

structure Removed (src : Buffer) where
  target : Buffer
  effect : RemoveEffect src target

def remove (src : Buffer) : Except String (Removed src) := do
  let p ← qualify src
  match result : RuntimeTrailingRemoval.remove src with
  | .error _ => False.elim (by obtain ⟨_,ok,_⟩ := p.success; simp [result] at ok)
  | .ok dst => return ⟨dst,by obtain ⟨_,ok,effect⟩ := p.success; cases ok.symm.trans result; exact effect⟩

theorem remove_useful (p : Plan src) : ∃ r, remove src = .ok r := by
  obtain ⟨dst,ok,effect⟩ := p.success
  refine ⟨⟨dst,effect⟩,?_⟩
  simp only [remove,qualify_of_plan p,Bind.bind,Except.bind]
  split
  · rename_i error found
    simp [ok] at found
  · rename_i output found
    obtain rfl := Except.ok.inj (ok.symm.trans found)
    rfl
end ElfDenotation.TracedPath
