import FromOriginal
open Patchelf Elf ClassView StoredNeeded PoolAppend
namespace EarlierRoot

deriving instance DecidableEq for Span, Format, LoadPages

def atUse (ws : Worlds) (page role : Nat) : Except String (List LoadPages × Nat) := do
  let some (_,rs) := ws.find? (fun w => w.1==page) | throw "unsupported requested page size"
  let some r := rs[role]? | throw "missing requested activation"
  return r

def observe (b : ByteArray) (page role : Nat) (tab : Span) := do
  let v ← view b
  let (ls,_) ← atUse (← active v b) page role
  read v b ls tab

def Offer.retain (q : Offer src text) (page role : Nat) (tab : Span) :
    Except String (PLift (∃ value,observe src page role tab=.ok value ∧
      observe (emit src q.ws) page role tab=.ok value)) := do
  let mark {α : Type} (r : Except String α) : Except String {x // r=.ok x} := MonadAttach.attach (m := ExceptT String Id) r
  let ⟨v,sv⟩ ← mark (view src)
  let ⟨ws,sw⟩ ← mark (active v src)
  let ⟨(ls,pht),origin⟩ ← mark (atUse ws page role)
  let ⟨r,fresh⟩ ← mark (atUse q.uses page role)
  let ⟨matchUse⟩ ← needProof (r=(ls,pht) ∧ q.vf.format=v.format) "source binding or ELF encoding changed"
  let ⟨allowed,lic⟩ ← mark (license v src q.ws ls tab)
  if flag : allowed then
    return ⟨by
      obtain ⟨n,before,after⟩ := license_sound matchUse.2 (lic.trans (congrArg Except.ok flag))
      exact ⟨n,by simpa only [observe,sv,sw,origin,bind,Except.bind] using before,
      by simpa only [observe,q.interpreted,q.activated,fresh,matchUse.1,bind,Except.bind] using after⟩⟩
  else throw "previously elected DYNAMIC or pool conflicts with assignments"
end EarlierRoot
