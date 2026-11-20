import LeadingRemoval
namespace ElfDenotation.CommonRemoval
open Growth LocalRoles RoleCore SharedDocument DirectBoundary NameOnly.RuntimeCore RuntimeTrailingRemoval SharedDynamicFormat
abbrev Row := NameOnly.RuntimeCore.Dynamic

def lastWrites (c : SymbolRunpathChoice.Context src) (kept : List Row) : SymbolRunpathChoice.Ranges :=
  [(c.runtime.owner.offset.val+kept.length*16,8)]
def firstWrites (b : Boundary src) : SymbolRunpathChoice.Ranges :=
  [(b.image.layout.program.offset.val,b.image.layout.program.fileSize.val-16)]

inductive Plan (src : Buffer)
| trailing (c : SymbolRunpathChoice.Context src) (p : Payload) (kept : List Row) (last : Row)
    (de : decode owners src c.runtime.order c.runtime.programs = .ok p)
    (g : Resources src c.runtime.header c.runtime.owner p kept last)
    (clear : SymbolRunpathChoice.clear c (lastWrites c kept) = true)
| leading (c : SymbolRunpathChoice.Context src) (b : Boundary src) (first : Row) (tail : List Row)
    (read : readBoundary src = .ok b) (g : Leading b first tail)
    (clear : SymbolRunpathChoice.clear c (firstWrites b) = true)

def tryTrailing (c : SymbolRunpathChoice.Context src) : Except String (Plan src) := do
  let ⟨p,de⟩ ← MonadAttach.attach (decode owners src c.runtime.order c.runtime.programs)
  match p.rows.reverse with
  | last::rest =>
    if g : Resources src c.runtime.header c.runtime.owner p rest.reverse last then
      if ok : SymbolRunpathChoice.clear c (lastWrites c rest.reverse) = true then
        return .trailing c p rest.reverse last de g ok
      else throw "trailing tag overlaps selected symbol resources"
    else throw "sole trailing path with clear resources required"
  | [] => throw "empty DYNAMIC"

def tryLeading (c : SymbolRunpathChoice.Context src) : Except String (Plan src) := do
  let ⟨b,hb⟩ ← MonadAttach.attach (readBoundary src)
  match b.image.dynamic.rows with
  | first::tail =>
    if g : Leading b first tail then
      if ok : SymbolRunpathChoice.clear c (firstWrites b) = true then
        return .leading c b first tail hb g ok
      else throw "leading shift overlaps selected symbol resources"
    else throw "sole leading path with tight clear DYNAMIC required"
  | [] => throw "empty DYNAMIC"

def qualify (src : Buffer) : Except String (Plan src) := do
  let c ← SymbolRunpathChoice.capture src
  match tryTrailing c with
  | .ok plan => return plan
  | .error _ => tryLeading c

/-- Any independent elected source/resources suffice for automatic discovery. -/
theorem qualify_of_plan (plan : Plan src) : ∃ chosen, qualify src = .ok chosen := by
  cases plan with
  | trailing c p kept last de g ok =>
    have found : tryTrailing c = .ok (.trailing c p kept last de g ok) := by
      simp only [tryTrailing,SharedLoadGeometry.attach_ok _ de,Bind.bind,Except.bind,g.rows,
        List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
        List.reverse_reverse,g,ok,↓reduceDIte,Pure.pure,Except.pure]
    exact ⟨.trailing c p kept last de g ok,by simp [qualify,SymbolRunpathChoice.capture_source c,found,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
  | leading c b first tail hb g ok =>
    have found : tryLeading c = .ok (.leading c b first tail hb g ok) := by
      simp only [tryLeading,SharedLoadGeometry.attach_ok _ hb,Bind.bind,Except.bind,g.rows,g,ok,
        ↓reduceDIte,Pure.pure,Except.pure]
    cases ht : tryTrailing c with
    | ok p => exact ⟨p,by simp [qualify,SymbolRunpathChoice.capture_source c,ht,Bind.bind,Except.bind,Pure.pure,Except.pure]⟩
    | error _ => exact ⟨.leading c b first tail hb g ok,by simp [qualify,SymbolRunpathChoice.capture_source c,ht,found,Bind.bind,Except.bind]⟩
end ElfDenotation.CommonRemoval
