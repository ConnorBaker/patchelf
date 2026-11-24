import OneInput
import Editor.DynamicPrefixProof
import Batteries.Tactic.OpenPrivate
open Editor CommandLaw
open private Command options change readInput from Main

private theorem flagArgs (file : String) (plain : file.startsWith "-" = false) :
    options start ["--no-default-lib",file] = pure (some (fileCommand (some file) false none true)) := by
  unfold start fileCommand
  rw [options,options]
  · simp [options,Option.toArray,plain]; rfl
  all_goals intros; subst file; revert plain; decide +kernel

theorem CommandLaw.noDefaultLib_existing (file : String) (plain : file.startsWith "-" = false)
    (q : Dynamic.ExistingFlag src) (head : Header.check src = .ok ())
    (read : IO.FS.readBinFile file w = .ok src wr) (saved : writeOutput file q.output wr = .ok () t) :
    main ["--no-default-lib",file] w = .ok 0 t ∧
    Dynamic.prefixWords q.output = .ok (Dynamic.flagWords (q.xs++[(0,q.terminal)])) ∧
    (Dynamic.prefixWords q.output).map (fun rs => (rs.findRev? (·.1 == Dynamic.flags1)).any
      (fun r => r.2 &&& Dynamic.nodeflib != 0)) = .ok true := by
  have ⟨flag,changed,words⟩ := Dynamic.noDefaultLib_existing q
  obtain ⟨et,ty⟩ := typeWord head
  have pb {α β : Type} (a : α) (f : α → IO β) : (pure a >>= f) = f a := rfl
  have action : change src (fileCommand (some file) false none true) = pure q.output := by
    simp [change,fileCommand,head,ty,IO.ofExcept,flag,pb,ByteArray.isEmpty]
  have diff : (q.output != src) = true := by
    change (!(q.output.data == src.data)) = true
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
    exact fun h => changed (ByteArray.ext h)
  have opts := flagArgs file plain
  simp only [start,fileCommand,Option.toArray] at opts action
  refine ⟨?_,words,?lastFlag⟩
  case lastFlag => rw [words]; exact congrArg Except.ok q.effective
  simp only [main,List.isEmpty_cons,Bool.false_eq_true,if_false,opts,← Array.forIn_toList,
    List.forIn_cons,List.forIn_nil,readInput,bindIO,catchIO,pureIO,read,action,diff,Bool.or_true,if_true,Option.filter_none,Option.getD_none,saved]
