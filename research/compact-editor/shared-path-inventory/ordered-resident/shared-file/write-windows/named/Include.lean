import Named
open Editor Header Dynamic FileReading Wheel
open private scopeAt scope_source format_head from Named
open private withNamedInput require from Editor.Dynamic

namespace Fit.Named
set_option linter.unusedSimpArgs false
abbrev Data := Entry × Entry × ByteArray × List WordRow
def fields (p : PathInput src ws) : Data := (p.dyn,p.str,p.pool,p.words)
private def snapshot (src : ByteArray) : Except String (Option Data) :=
  withNamedInput src (some none) fun d s p => do return some (d,s,p,← queryWords (format src) (d.file.bytes src))

set_option maxHeartbeats 1200000 in
theorem complete (src : ByteArray) (ws : Writes) (data : Data)
    (h : snapshot (emit src ws) = .ok (some data)) :
    (project src ws).map fields = some data := by
  let out := emit src ws
  let v := View.schedule src ws
  have fv : v = View.source out := View.schedule_eq _ _
  change snapshot out = _ at h
  unfold snapshot withNamedInput at h
  cases sc : namedScope out with
  | error => simp [sc,bind,Except.bind] at h
  | ok scope =>
    have sc' : scopeAt v = .ok scope := by rw [fv,scope_source,sc]
    cases dn : namedIn scope ".dynamic" with
    | error => simp [sc,dn,bind,Except.bind] at h
    | ok d =>
      by_cases bits : d.kind = 8
      · simp [sc,dn,bits,bind,Except.bind,pure,Except.pure] at h
      cases sn : namedIn scope ".dynstr" with
      | error => simp [sc,dn,bits,sn,bind,Except.bind] at h
      | ok s =>
        by_cases sb : s.file.stop ≤ out.size
        case neg => simp [sc,dn,bits,sn,sb,require,bind,Except.bind] at h
        by_cases nul : (s.file.bytes out)[(s.file.bytes out).size-1]? = some 0
        case neg => simp [sc,dn,bits,sn,sb,nul,require,bind,Except.bind,pure,Except.pure] at h
        by_cases db : d.file.stop ≤ out.size
        case neg => simp [sc,dn,bits,sn,sb,nul,db,require,bind,Except.bind,pure,Except.pure] at h
        by_cases align : d.file.pos % (format out).width = 0
        case neg => simp [sc,dn,bits,sn,sb,nul,db,align,require,bind,Except.bind,pure,Except.pure] at h
        cases read : queryWords (format out) (d.file.bytes out) with
        | error => simp [sc,dn,bits,sn,sb,nul,db,align,read,require,bind,Except.bind,pure,Except.pure] at h
        | ok rows =>
          simp [sc,dn,bits,sn,sb,nul,db,align,read,require,bind,Except.bind,pure,Except.pure] at h
          subst data
          have size : v.size = out.size := congrArg View.size fv
          have slice (a : Area) : v.read a.pos a.stop = a.bytes out := by rw [fv]; rfl
          have fmt : format (v.read 0 64) = format out := by rw [fv]; exact (format_head _).symm
          change scopeAt (View.schedule src ws) = _ at sc'
          unfold project
          simp only [acquire,witness_ok sc',witness_ok dn,witness_ok sn,Except.toOption,bind,Option.bind_some]
          change ∀ a : Area, (View.schedule src ws).read a.pos a.stop = a.bytes out at slice
          change (View.schedule src ws).size = out.size at size
          change format ((View.schedule src ws).read 0 64) = format out at fmt
          have projected : queryWords (format ((View.schedule src ws).read 0 64)) ((View.schedule src ws).read d.file.pos d.file.stop) = .ok rows := by rw [fmt,slice,read]
          simp [witness_ok projected,fields,slice,size,fmt,bits,db,sb,nul,align,read,verified,witness_ok read,pure,bind]
end Fit.Named
