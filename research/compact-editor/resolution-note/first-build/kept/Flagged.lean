import Keep
import FileFirst
open Editor Editor.ResolutionSearch CommandLaw
theorem CacheFlag.first {src desc} (ticket : Joint.WritesNote src desc) (file : String)
    (plain : file.startsWith "-" = false) (read : readFileMode file w = .ok (false,src) wr)
    (head : Header.check src = .ok ()) (names : Dynamic.namedNames? src = .ok (some ns))
    (snap : Snapshot P ns hint readable) (hw : P wr) (resolved : resolve (m := Id) hint readable ns = .ok desc) :
    ∃ t, P t ∧ descriptor ns none wr = .ok (.ok desc) t ∧
      main ["--no-clobber-old-sections","--build-resolution-cache",file] w = writeResult file ticket.result t := by
  rw [CacheFlag.main_eq file plain]
  exact Joint.file ticket file plain read head names snap hw resolved
#print axioms CacheFlag.first
