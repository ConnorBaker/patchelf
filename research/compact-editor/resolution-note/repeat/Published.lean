import Main
import Snapshot
import Batteries.Tactic.OpenPrivate
import Init.Data.Range.Lemmas
open Editor Editor.ResolutionSearch
open private Command Command.mk options change from Main

theorem Editor.ResolutionCache.build_same
    (sn : Snapshot P ns hint readable) (hn : Dynamic.namedNames? src = .ok (some ns))
    (hr : resolve (m := Id) hint readable ns = .ok desc)
    (hi : ResolutionNote.inspect src = .ok ⟨some (some desc),[desc]⟩) (pg : Option Nat) :
    Observes P (build src pg) src := by
  simp only [build, hn, IO.ofExcept]
  apply Observes.bind (Observes.pure (a := some ns))
  apply Observes.bind (hr ▸ sn.observed)
  change Observes P (IO.ofExcept (ResolutionNote.publish src desc pg)) src
  rw [ResolutionNote.publish_same pg hi]
  exact .pure

private def cacheCmd (file : Option String) (build : Bool) (page : Option Nat) : Command :=
  Command.mk file none page false .empty false none false none false none false false false build
    [] [] {} false false false none none []

theorem CommandLaw.cacheOn (src : ByteArray) (file : String) (pg : Option Nat)
    (head : Header.check src = .ok ()) (word : Header.word src 16 2 (src[5]! == 2) = .ok et) :
    change src (cacheCmd (some file) true pg) =
      ResolutionCache.build src pg := by
  have pb {α β : Type} (a : α) (f : α → IO β) : (pure a >>= f) = f a := rfl
  simp [change,cacheCmd,head,word,IO.ofExcept,pb,ByteArray.isEmpty]
private theorem optsCache (file : String) (plain : file.startsWith "-" = false) :
    options (cacheCmd none false none) ["--build-resolution-cache",file] = pure (cacheCmd (some file) true none) := by
  unfold cacheCmd
  rw [options,options]
  · simp only [plain, Bool.false_eq_true, if_false]; rfl
  all_goals intros; subst file; revert plain; decide +kernel
private theorem typeWord (head : Header.check src = .ok ()) :
    ∃ et, Header.word src 16 2 (src[5]! == 2) = .ok et := by
  have hs : 18 ≤ src.size := by
    by_cases tooShort : 18 ≤ src.size
    · exact tooShort
    have lt : src.size < (if src.data[4]? == some 1 then 52 else 64) := by split <;> omega
    unfold Header.check at head
    split at head <;> simp_all
  unfold Header.word
  simp only [show ¬16+2 > src.size from by omega, if_false]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ⟨_,rfl⟩

theorem CommandLaw.build_same
    (sn : Snapshot P ns hint readable) (hn : Dynamic.namedNames? src = .ok (some ns))
    (hr : resolve (m := Id) hint readable ns = .ok desc)
    (hi : ResolutionNote.inspect src = .ok ⟨some (some desc),[desc]⟩)
    (file : String) (plain : file.startsWith "-" = false) (read : IO.FS.readBinFile file w = .ok src w')
    (hw : P w') (head : Header.check src = .ok ()) :
    ∃ t, main ["--build-resolution-cache",file] w = .ok 0 t ∧ P t := by
  obtain ⟨et, word⟩ := typeWord head
  obtain ⟨t, he, ht⟩ := ResolutionCache.build_same sn hn hr hi none w' hw
  refine ⟨t, ?_, ht⟩
  have same : (src != src) = false := by change (!(src.data == src.data)) = false; simp
  have bindIO {α β : Type} (x : IO α) (f : α → IO β) (w) :
      (x >>= f) w = (match x w with | .ok a s => f a s | .error e s => .error e s) := by
    change EST.bind x f w = _; unfold EST.bind; cases x w <;> rfl
  have catchIO {α : Type} (x : IO α) (f : IO.Error → IO α) (w) :
      (tryCatch x f) w = (match x w with | .ok a s => .ok a s | .error e s => f e s) := by
    change EST.tryCatch x f w = _; unfold EST.tryCatch; cases x w <;> rfl
  have pureIO {α : Type} (a : α) (w) : (pure a : IO α) w = .ok a w := rfl
  have opts := optsCache file plain
  have action := CommandLaw.cacheOn src file none head word
  unfold cacheCmd at opts action
  simp only [main,opts,bindIO,catchIO,pureIO,read,action,he,same]
  rfl

theorem CommandLaw.build_deferred
    (dirs : ∀ d ∈ directories ns, d[0]? != some 47 || d.data.contains 36)
    (hn : Dynamic.namedNames? src = .ok (some ns))
    (hr : resolve (m := Id) (fun _ => true) (fun _ => false) ns = .ok desc)
    (hi : ResolutionNote.inspect src = .ok ⟨some (some desc),[desc]⟩)
    (file : String) (plain : file.startsWith "-" = false)
    (read : IO.FS.readBinFile file w = .ok src w') (head : Header.check src = .ok ()) :
    main ["--build-resolution-cache",file] w = .ok 0 w' := by
  obtain ⟨_, h, rfl⟩ := CommandLaw.build_same (Snapshot.deferred (P := (· = w')) dirs)
    hn hr hi file plain read rfl head
  exact h
