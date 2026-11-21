from pathlib import Path
import sys
here,dest=map(Path,sys.argv[1:])
s=(here/'SourceRights.lean').read_text().replace('import NoteRights','import WholeMinimal').replace('def admit (','def admitWhole (').replace('#print axioms CacheRights.admit','#print axioms CacheRights.admitWhole')
a=s.index('    now.size=bs.size');b=s.index('  return ⟨by',a)
s=s[:a]+'''    now=bs ∧ (match cacheNotesIn old.1.format a bs with | .ok [] => true | _ => false)=true)
    "whole original NOTE payload required" 
'''+s[b:]
a=s.index('    have notes (');s=s[:a]+'''    have oldNotes (b : RuntimeNoteArea) (hb : b∈ls) : cacheNotesIn old.1.format b (b.area.bytes input)=.ok [] := by
      have h := (seen b hb).2
      split at h <;> simp_all
'''+s[a:]
a=s.index('      have data := seen b hb');b=s.index('    rw [fmt]',a)
s=s[:a]+'''      have bytes := (seen b hb).1
      rw [place] at bytes
      rw [bytes]
      exact bytesOnly _ b a _ eq.2.2.1 eq.2.2.2.1 (oldNotes b hb)
'''+s[b:]
a=s.index('    have oldNotes',s.index('    have seenQ'));b=s.index('    have oldName',a);s=s[:a]+s[b:]
(dest/'WholeRights.lean').write_text(s)
