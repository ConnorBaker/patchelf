import NixFixup
open Editor.SearchPath Recorded
namespace Legacy
abbrev Probe := ByteArray × Bool
def probes (eligible : ByteArray → Bool) (name : ByteArray) : Bool → List ByteArray → List Probe
  | false, _ | _, [] => []
  | true, d :: ds =>
    if d[0]? = some 47 then
      let path := d.push 47 ++ name
      (path, eligible path) :: probes eligible name (!(eligible path)) ds
    else probes eligible name true ds

private abbrev NS (dep : ByteArray) (live : Bool) := if live then [dep] else []

theorem previous (eligible : ByteArray → Bool) (dep : ByteArray) (live : Bool) (dirs : List ByteArray) :
    NixFixup.probes eligible dep live dirs = probes eligible dep live dirs := by
  simp only [NixFixup.probes,Recorded.answerDirs,shrinkDirs,List.isEmpty_nil,Bool.true_or,Bool.not_true,Bool.false_eq_true,
    ite_false,Bool.true_and,ite_true,StateT.run]
  let step (d : ByteArray) (s : List ByteArray × Array ByteArray) : M (ForInStep (List ByteArray × Array ByteArray)) := do
    if !(d[0]? != some 47) then
      let rest ← s.1.filterM fun n => return !(← ask eligible (d.push 47 ++ n))
      if rest.length == s.1.length then return .yield (s.1,s.2)
      else return .yield (rest,s.2.push d)
    else return .yield (s.1,s.2.push d)
  have aux (ds : List ByteArray) (b : Bool) (kept : Array ByteArray) (acc : Log) :
      ((forIn ds (NS dep b,kept) step) acc).2 = (probes eligible dep b ds).reverse ++ acc := by
    induction ds generalizing b kept acc with
    | nil => cases b <;> rfl
    | cons d ds ih =>
      rw [List.forIn_cons]
      by_cases h : d[0]? = some 47 <;> cases b <;> cases e : eligible (d.push 47 ++ dep) <;>
        simp [step,probes,h,NS,List.filterM,List.filterAuxM,ask,StateT.bind,bind,pure,StateT.pure,e]
      all_goals first | simpa [NS,step,probes,List.filterM,List.filterAuxM,ask,StateT.bind,bind,pure,StateT.pure] using ih false _ _ | simpa [NS,step,List.filterM,List.filterAuxM,ask,StateT.bind,bind,pure,StateT.pure] using ih true _ _
  have foo := aux dirs live #[] []
  let render (s : List ByteArray × Array ByteArray) : M ByteArray :=
    if s.2.size == 1 && s.2[0]! == ByteArray.empty then pure ":".toUTF8 else
      pure ((s.2.toList.intersperse ":".toUTF8).foldl (· ++ ·) ByteArray.empty)
  change ((fun x : ByteArray × Log => (x.1,x.2.reverse)) (((forIn dirs (NS dep live,#[]) step >>= render) : M ByteArray) [])).2 = _
  generalize hz : (forIn dirs (NS dep live,#[]) step : M _) [] = z at foo
  change (render ((forIn dirs (NS dep live,#[]) step : M _) []).1 ((forIn dirs (NS dep live,#[]) step : M _) []).2).2.reverse = _
  rw [hz]; simp [render,foo,Pure.pure]
  split <;> exact List.reverse_reverse _

end Legacy
