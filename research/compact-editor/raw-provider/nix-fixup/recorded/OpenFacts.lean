import OneInput
import Editor.SearchPath
open CommandLaw Editor.SearchPath
set_option linter.unusedSimpArgs false
namespace Recorded

def providerLabel (p : ByteArray) := some ((String.fromUTF8? p).getD (reprStr p.data))

theorem missing (p requester : ByteArray) (clean : p.data.contains 0 = false)
    (openMiss : openBytes p (providerLabel p) w = .error (.noFileOrDirectory fn code msg) after) :
    provider requester p none w = .ok false after := by
  unfold providerLabel at openMiss
  simp only [provider,clean,Bool.false_eq_true,↓reduceIte,catchIO,bindIO,openMiss,EarlyReturnT.return,EarlyReturn.runK,pureIO]
  rfl

theorem readHeader (p requester header : ByteArray) (clean : p.data.contains 0 = false)
    (opened : openBytes p (providerLabel p) w = .ok handle mid) (read : handle.read 52 mid = .ok header after)
    (size : 52 ≤ header.size) (magic : header.extract 0 4 = ⟨#[127,69,76,70]⟩)
    (version : header[6]! = 1) (classOK : header[4]! = 1 ∨ header[4]! = 2) :
    provider requester p none w =
      .ok (header[4]? == requester[4]? && header.extract 18 20 == requester.extract 18 20) after := by
  unfold providerLabel at opened
  rcases classOK with c | c <;>
    simp only [provider,clean,Bool.false_eq_true,↓reduceIte,bindIO,catchIO,opened,read,Nat.not_lt_of_ge size,magic,beq_self_eq_true,version,c,Bool.true_or,Bool.or_true,ite_self,decide_true,EarlyReturnT.return,EarlyReturn.runK,pureIO] <;> rfl
end Recorded
