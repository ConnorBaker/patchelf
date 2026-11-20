import RawPublic
namespace Patchelf.Research.RawCertificate
open Elf Elf.ClassView ProductionInsertion CLI

/-- A finite validation experiment for byte-valued requests. -/
structure Effect (src text out : ByteArray) : Prop where
  parsed : (parse src).isOk = true
  emitted : setClassPath src text false none 4096 false = .ok out
  valid : validateBytes out = .ok ()
  meanings : ∃ refs, stringViews src = .ok (refs,refs) ∧
    stringViews out = .ok (refs.push (29,text), refs.push (29,text))

private instance : ReflBEq ByteArray where
  rfl := by intro b; cases b with | mk data => change (data == data) = true; simp

def sample (src text : ByteArray) : Except String {out : ByteArray // Effect src text out} := do
  if parsed : (parse src).isOk = true then
    match old : stringViews src with
    | .error err => throw err
    | .ok (refs,other) =>
      if eq : refs = other then
        match written : setClassPath src text false none 4096 false with
        | .error err => throw err
        | .ok out =>
          match valid : validateBytes out with
          | .error err => throw (reprStr err)
          | .ok () =>
            let wanted := refs.push (29,text)
            match newRead : stringViews out with
            | .error err => throw err
            | .ok (a,b) =>
              if chosen : a = wanted ∧ b = wanted then
                return ⟨out,parsed,written,valid,refs,eq ▸ old,by simpa only [chosen.1,chosen.2] using newRead⟩
              else throw "requested ordered strings differ"
      else throw "source readers disagree"
  else throw "source typed parse refused"

theorem Effect.main_at {src raw out : ByteArray} (h : Effect src raw out) (s dest : String)
    (first afterOperand : Void IO.RealWorld) (ambiguous : s.contains '�' = true)
    (arg : processOperand 2 s first = .ok raw afterOperand)
    (literal : s.startsWith "@" = false) (literalDest : dest.startsWith "@" = false) (named : dest ≠ "")
    (reached : ReachedSource src afterOperand) :
    main ["--set-rpath",s,"--output",dest,"input.elf"] first = literalCommand dest out afterOperand :=
  raw_publication_at s dest src raw out first afterOperand ambiguous arg literal literalDest named
    reached h.parsed h.valid h.emitted

def probe (file : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile file
  for bytes in [ByteArray.mk #[122,255],"z�".toUTF8] do
    let out ← IO.ofExcept (sample src bytes)
    IO.println s!"bytes={bytes.data.toList} certified-size={out.val.size}"

end Patchelf.Research.RawCertificate
