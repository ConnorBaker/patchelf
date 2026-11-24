import Legacy
import Sites

theorem versions_compat (f : Editor.Header.Format) (length p size n : Nat) (definition : Bool) :
    Editor.Versions.layout (fun p => Acquisition.field f p 4) f length p size n definition = Editor.LegacyVersions.wordQuery f length p size n definition := rfl

theorem file_versions_compat (b : ByteArray) (f : Editor.Header.Format) (p size n : Nat) (definition : Bool) :
    (Editor.Versions.wordQuery f b.size p size n definition).run.run b =
      (Editor.LegacyVersions.wordQuery f b.size p size n definition).run.run b :=
  (VersionOptic.staged_same f b p size n definition).trans (congrArg (fun q : Acquisition.Reading _ => q.run.run b) (versions_compat ..))
