from pathlib import Path
import subprocess as sp,sys
r,editor,w=map(Path,sys.argv[1:]); r=r.resolve(); editor=editor.resolve(); w=w.resolve()
ref=sp.check_output(['git','-C',r,'show','443ff8a49487c23e68ddd465dd0c2f0bd6792e77:research/compact-editor/shared-path-inventory/forward-existing/cross-family/NameFold.lean'],text=True)
ini=(editor/'Editor/Dynamic.lean').read_text()
nf=ref[ref.index('namespace NameFold'):ref.index('theorem inContext')]
p=nf.index('theorem all')
raw='''def rawAssign (f : Format) (pool : ByteArray) (rs : List Reference) (req : Request) (keep : Bool) :=
  rs.foldlM (step f pool req keep) (pool,[])
'''
nf=nf[:p]+raw+nf[p:].replace('assign f original refs request keep','rawAssign f original refs request keep')
st=nf[nf.index('private def step'):nf.index('private theorem row')];st=st.replace('private def step','private def tagged').replace('(ByteArray × Writes)','(ByteArray × Offers)').replace('((Operand.offset (Reference.toOperand r))-f.width,f.encode (if role == .dynamic 15 then 15 else 29) f.width) :: words','(((Operand.offset (Reference.toOperand r))-f.width,f.encode (if role == .dynamic 15 then 15 else 29) f.width),none) :: words').replace('((Operand.offset (Reference.toOperand r)),f.encode index (Operand.width (Reference.toOperand r))) :: words','(((Operand.offset (Reference.toOperand r)),f.encode index (Operand.width (Reference.toOperand r))),some name) :: words')
st=st.replace("(acc : ByteArray × Writes)","(acc : ByteArray × Offers)").replace("else ftag :: words","else (ftag,none) :: words")
row=nf[nf.index('  let old :=',nf.index('private theorem row')):nf.index('private theorem traverse')].replace('[legacy,step,bne','[forget,tagged,step,bne')
row=row.rstrip()+" <;> split <;> rfl\n\n"
extra='''private def forget (p : ByteArray × Offers) := (p.1,p.2.map Prod.fst)
private theorem words_row (f : Format) (original pool : ByteArray) (request : Request) (keep : Bool) (ws : Offers) (r : Reference) :
    forget <$> tagged f original request keep (pool,ws) r =
      step f original request keep (pool,ws.map Prod.fst) r := by
'''+row+'''private theorem words_many (f : Format) (original : ByteArray) (req : Request) (keep : Bool) (rs : List Reference) (pool : ByteArray) (ws : Offers) :
    forget <$> rs.foldlM (tagged f original req keep) (pool,ws) =
      rs.foldlM (step f original req keep) (pool,ws.map Prod.fst) := by
  induction rs generalizing pool ws with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,← words_row]
    cases h : tagged f original req keep (pool,ws) r with
    | error _ => rfl
    | ok p => obtain ⟨x,y⟩ := p; exact ih x y
theorem forgotten (f : Format) (pool : ByteArray) (rs : List Reference) (req : Request) (keep : Bool) :
    forget <$> assign f pool rs req keep = stock f pool rs req keep := by
  rw [all]; exact words_many f pool req keep rs pool []
end NameFold
'''
(w/'Editor').mkdir(parents=True,exist_ok=True);(w/'Editor/Dynamic.lean').write_text(ini+'\nnamespace Editor.Dynamic\nopen Acquisition Header\n'+nf+st+extra+'\nend Editor.Dynamic\n')
old=sp.check_output(['git','-C',r,'show','5738d9a6c:editor/Editor/Dynamic.lean'],text=True)
original=old[old.index('def realize ('):old.index('def edit (')].replace('def realize (','private def previousRealize (').replace('← assign (','← NameFold.stock (')
control=(r/'research/compact-editor/shared-path-inventory/ordered-resident/bridge.tail').read_text()
a=control.index('  have writer');b=control.index('  apply sameBind;',a);control=control[:a]+'  unfold previousRealize realize\n'+control[b:]
control=control.replace('  apply sameBind; rintro ⟨pool,ix⟩','''  dsimp only
  apply mappedBind (e := (NameFold.forgotten _ _ _ _ _).symm); rintro ⟨pool,os⟩
  dsimp only [NameFold.forget]''').replace('src rs.2 ix','src rs.2 (os.map Prod.fst)').replace('src pool rs.2 refs req keep ix = .ok ix','src pool rs.2 keep os = .ok (os.map Prod.fst)')
i=control.index('set_option maxHeartbeats')
control=control[:i]+'''private theorem mappedBind (m : E α) (forget : α → β) {original : E β} (e : original = forget <$> m) (f : β → E γ) (g : α → E γ) (h : ∀ x, refines (f (forget x)) (g x)) :
    refines (original >>= f) (m >>= g) := by
  rw [e]
  cases m with
  | error _ => exact fun _ h => by cases h
  | ok a => exact h a
'''+control[i:]
s=(w/'Editor/Dynamic.lean').read_text();s=s[:s.rindex('end Editor.Dynamic')]+original+control
(w/'Editor/Dynamic.lean').write_text(s)
