import Admission
open Patchelf Elf ClassView StoredNeeded CLI I386Image PathlessAdmission
def familyAt (src : ByteArray) (code : UInt8) : Except String (Family src code) := do
  let ⟨v,h⟩ ← getRead (view src)
  let ⟨n,c,l,m,abi⟩ ← demand (v.format.wide=false ∧ src[4]?=some 1 ∧ src[5]?=some 1 ∧
    (Format.mk false (src[5]? == some 2)).field src (Format.mk false (src[5]?==some 2)).header 0 .machine=3 ∧
    src[7]?=some code) "source header"
  let ⟨d,hd⟩ ← getRead (v.section src ".dynamic")
  let ⟨p,hp⟩ ← getRead (v.section src ".dynstr")
  let ⟨i,hi⟩ ← getRead (uniqueIndex v.sections (·==p) "dynamic string pool")
  let ⟨r,hr⟩ ← getRead (v.dynamicStrings src)
  let ⟨rs,hrs⟩ ← getRead (v.stringRoles src pathStringTag)
  let ⟨nc,absent,roles⟩ ← demand ((v.section src ".note.nixos.ldcache").isOk=false ∧
    r.any (fun x => x.1==15 || x.1==29)=false ∧ ∀x∈rs,(observePathRole x).paths=#[]) "source paths/cache"
  let ⟨a,ha⟩ ← getRead (i386PathObjects src)
  let ⟨b,hb⟩ ← getRead (i386Imports src)
  let ⟨z,hz⟩ ← getRead (osPathPayloads src)
  return ⟨v,h,n,c,l,m,abi,d,p,hd,hp,⟨i,hi⟩,nc,r,hr,absent,rs,hrs,roles,⟨a,ha⟩,⟨b,hb⟩,⟨z,hz⟩⟩
def runFamily : IO Unit := do
  let some dir ← IO.getEnv "SOURCE_DIRECTORY" | throw (IO.userError "missing source directory")
  for name in ["source.elf","200-200-200","208-240-200","actual-main.elf"] do
    let src ← IO.FS.readBinFile (System.FilePath.mk dir / name)
    match familyAt src 0 with
    | .ok h => IO.println s!"{name} source family, {h.roles.length} roles"
    | .error e => IO.println s!"{name} declined: {e}"
#eval runFamily
