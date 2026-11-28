"""Kernel-check the existing CacheContribution definitions and resident lemma on each trial.
Pass the general and dormant theory directories in order. Each supplies its own checked source.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

HERE = Path(__file__).resolve().parent
source = (HERE / 'CacheContribution.lean').read_text().split('theorem published',1)[0]
source = source.replace('import CachedPath','import ElfTheory.CacheBuild')
COMMON = r'''open Editor Editor.Header ElfTheory.CacheBuild

def clean : NoteState := (some ⟨none,[]⟩,some ([],[]))
def created (ps : Array Entry) (d p : ByteArray) : NoteState :=
  (some ⟨some (some d),[d]⟩,some ([p],[(p,pageSizes.map fun q => if compatible ps q then some p else none)]))

theorem of_created (ps : Array Entry) (d p : ByteArray) :
    installs clean (created ps d p) d p := by
  simp [clean,created,installs,once,appendPacket,List.map_map,Function.comp_def,Option.map_map]
'''
GENERAL = r'''theorem published (absent : inspect src = .ok ⟨none,[]⟩)
    (ok : ElfTheory.CacheBuild.publish src desc = .ok out) :
    installs (state src) (state out) desc (encode (format src) desc) := by
  rcases publish_fresh absent ok with ⟨_,h⟩ | ⟨bare,s,_,_,_,_,eq,_⟩
  · exact of_requested h.symm
  let pkt := encode (format src) desc
  have fresh : detachedRequest s.programs desc pkt = some (created s.programs desc pkt) := by
    simp [detachedRequest,requested,created,List.map_map,Function.comp_def]
  rw [bare,Option.some.inj (eq.trans fresh)]
  exact of_created s.programs desc pkt
'''
DORMANT = r'''private theorem carrying {v : Option α} {f : α → Option β} (p : β → Prop)
    (law : ∀ a b, f a = some b → p b) : ∀ b, (v >>= f) = some b → p b := by
  cases v with
  | none => simp
  | some a => exact law a

private theorem recipe (h : Dormant.Source.search? src desc = some s) :
    s.record = encode (format src) desc := by
  revert s
  unfold Dormant.Source.search?
  repeat' (apply carrying; intro _)
  intro s h
  cases Option.some.inj h
  rfl

theorem published (absent : inspect src = .ok ⟨none,[]⟩)
    (ok : ElfTheory.CacheBuild.publish src desc = .ok out) :
    installs (state src) (state out) desc (encode (format src) desc) := by
  cases orig : first src desc with
  | some r =>
    have same := (publish_attached absent orig).symm.trans ok
    obtain ⟨i,h⟩ := r.property
    rw [← Except.ok.inj same]
    exact of_requested h.symm
  | none =>
    cases chosen : Dormant.admit? src desc with
    | none => simp [ElfTheory.CacheBuild.publish,absent,orig,chosen,bind,Except.bind,throw] at ok
    | some r =>
      have same : r.val = out := by
        simpa [ElfTheory.CacheBuild.publish,absent,orig,chosen,bind,Except.bind,pure,Except.pure] using ok
      obtain ⟨bare,s,source,req,_⟩ := r.property
      let pkt := encode (format src) desc
      have fresh : Dormant.target s.programs desc s.record = created s.programs desc pkt := by
        simp [Dormant.target,created,pkt,recipe source,List.map_map,Function.comp_def]
      have whole : state out = created s.programs desc pkt :=
        (congrArg (fun b : ByteArray => state b) same).symm.trans (req.trans fresh)
      have step (a b c d : NoteState) (left : a = b) (right : c = d) :
          installs a c desc pkt = installs b d desc pkt := by cases left; cases right; rfl
      exact (step _ clean _ _ bare whole).trans (of_created s.programs desc pkt)
'''
if __name__ == '__main__':
    general, dormant = map(Path, sys.argv[1:])
    with TemporaryDirectory(prefix='patchelf-note-law-') as temp:
        attempt = Path(temp) / 'OriginalContribution.lean'
        for theory, theorem in [(general,GENERAL),(dormant,DORMANT)]:
            attempt.write_text(source + COMMON + '\n' + theorem + '\nend CacheContribution\n')
            subprocess.run(['lake','env','lean','-DwarningAsError=true',attempt],cwd=theory,check=True)
