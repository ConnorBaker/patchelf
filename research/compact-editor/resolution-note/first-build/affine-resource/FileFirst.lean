import Published
import PackageFirst
open Editor Editor.ResolutionSearch CommandLaw
open private fileEdit from Main
open private optsCache from Published
namespace Joint
/-- The external search may advance the world. A successful source construction reaches
    the ordinary writer there, including its own failure and diagnostic. -/
theorem file {src desc} (ticket : WritesNote src desc) (file : String) (plain : file.startsWith "-" = false)
    (read : readFileMode file w = .ok (false,src) wr) (headOk : Header.check src = .ok ())
    (names : Dynamic.namedNames? src = .ok (some ns)) (snap : Snapshot P ns hint readable)
    (hw : P wr) (resolution : resolve (m := Id) hint readable ns = .ok desc) :
    ∃ t, P t ∧ descriptor ns none wr = .ok (.ok desc) t ∧
      main ["--build-resolution-cache",file] w = writeResult file ticket.result t := by
  obtain ⟨t,h,ht⟩ := snap.observed none (by simp) wr hw
  rw [resolution] at h
  refine ⟨t,ht,h,?_⟩
  have act : fileEdit src (fileCommand (some file) true none false {} false) = (do
      let out ← ResolutionCache.build src none
      return if out != src then some out else none) := by
    simp [fileEdit,fileCommand,headOk,IO.ofExcept,ByteArray.isEmpty]
  rw [singleMode _ rfl file true false none {} (optsCache file plain)]
  apply writeResult_of
  simp [fileAction,bindIO,pureIO,read,act,ResolutionCache.build,names,IO.ofExcept,h,ticket.exactFile,
    Ne.symm ticket.changed]
  fileResult
end Joint
#print axioms Joint.firstBuild
#print axioms Joint.file
