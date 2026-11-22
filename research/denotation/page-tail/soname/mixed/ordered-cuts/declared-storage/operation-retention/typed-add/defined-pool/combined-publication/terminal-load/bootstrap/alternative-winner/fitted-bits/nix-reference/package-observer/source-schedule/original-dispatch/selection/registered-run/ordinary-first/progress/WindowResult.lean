import Apply
import ContextLaws
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace OrdinaryRun

attribute [local instance] byteArrayLawfulBEq

theorem observed (registered : opts.consumers = SourceWindow.observers va mask key)
    (h : checkFileContext opts src out = .ok ()) :
    (∃ before, SourceWindow.reading va mask src = .ok before ∧
      SourceWindow.reading va mask out = .ok before) ∧ ¬key.data.toList <:+: out.data.toList := by
  unfold checkFileContext at h
  rw [registered, EnrolledBootstrap.all] at h
  constructor
  · exact (EnrolledBootstrap.retain (name := "package window") _).mp (h _ (by simp [SourceWindow.observers]))
  · have absent := h ((SourceWindow.observers va mask key)[1]'(by simp [SourceWindow.observers])) (by simp [SourceWindow.observers])
    change need (!FileByte.contains out.data key.data) _ = .ok () at absent
    intro found
    simp [need,(FileByte.infix_iff ..).mpr found,throw] at absent
end OrdinaryRun
