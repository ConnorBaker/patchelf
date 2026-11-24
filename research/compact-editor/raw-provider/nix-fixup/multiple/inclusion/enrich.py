from pathlib import Path
import sys
d=Path(sys.argv[1])
old=(d/'SlotBefore.lean').read_text()
head=old[:old.index('namespace Fit.Before')].replace('import Slot','import SlotBefore\nimport FittingBridge\nimport Accept\nimport SourceSelect\nimport Slot',1)
head+='open private need checked present role idx optionEq pathPair inside qualifyNamed from SlotBefore\nopen private editedRef from PathConstruction\nnamespace Fit.Before\n'
n=old[old.index('private def qualifyNamed '):old.index('/-- Source admission')].replace('private def qualifyNamed ','private def enrichedNamed ',1)
n=n.replace('→ image out = .ok (inFile g out) →','→ ∀ hx : image out = .ok (inFile g out),')
n=n.replace('      pathNames? out true = .ok (some (ordered reversed provider path)) ∧ printPath? out = .ok (some path))) := do','''      (pathNames? out true = .ok (some (ordered reversed provider path)) ∧ printPath? out = .ok (some path)) ∧
      (FitPath.fittingNames src raw pos g (ordered reversed provider path) path room free hx).isSome)) := do''')
j=n.index('    have preserve');k=n.index('  ⟩',j)
n=n[:j]+'''    constructor
    · exact ⟨by
'''+n[j:k]+'''⟩
    · exact OldSource.namesAccepted room free geom tabEq namesEq namedDyn namedStr
        ⟨shstrRoom,dynRoom,strRoom,backed,aligned,keep⟩ wordRead roster bytes last
        (StringPool.retained _ post (StringPool.retained _ raw depName))
        (StringPool.fillPath_reads pre old path post capacity fits requestClean) named
'''+n[k:]
n=n.replace('    · exact ⟨by\n','    ·\n');a=n.index('    have preserve');b=n.index('⟩\n    · exact OldSource',a);n=n[:a]+'\n'.join('  '+line for line in n[a:b].rstrip().splitlines())+'\n'+n[b+2:]
q=old[old.index('def qualifiedAction '):old.index('def qualify (')].replace('def qualifiedAction ','def enhanced ',1).replace('WriteFact reversed src out text ∧ OrderedPublished reversed src out text','(Fit.qualifiedAction reversed src text).map Subtype.val = .ok out').replace('← qualifyNamed ','← enrichedNamed ')
j=q.index('    obtain ⟨roles,store⟩');q=q[:j]+'''    have final := namedFile pool geom named
    have different : out ≠ src := by
      intro eq; have last : pathNames? out true = .ok (some (ordered reversed provider path)) := final.1.1
      rw [eq,pathNames] at last
      cases reversed <;> simp [ordered] at last <;> exact changed last
    obtain ⟨s,hs,sv,srefs,_,sc,stg⟩ := FitPath.originalSelection fits requestClean prior imageSrc program cache
      operands references sourceReads cover width retired
    have bound : st.file.stop ≤ src.size := by
      rw [extent,←splitSrc];simp [Area.stop,ByteArray.size_append];omega
    have rr : refsIn (pre ++ old.push 0 ++ post) ops = .ok rs := prior ▸ spellings
    have nr : (Image.strtab g).file.bytes out = pre ++ raw ++ post := pool
    have decoded : refsIn ((Image.strtab g).file.bytes out) ops =
        .ok (s.rs.map (editedRef (setSearchPath false path))) := by
      rw [srefs,nr]; exact OldSource.rosterAccepted pre old path post capacity fits requestClean cover rr
    have namesAfter : FitPath.namesAfter (ordered reversed provider old) path = ordered reversed provider path := by
      cases reversed <;> rfl
    have chosen := OldSource.fittingAccepted (ns := ordered reversed provider old) s hs sv sc stg bound
      dir geometry observed room free safe touched operands (Bool.and_eq_true_iff.mp num).2 decoded
      (fun h => by rw [namesAfter]; exact final.2) different
    exact OldSource.outward reversed literal head pathNames changed cache chosen⟩
'''
(d/'Enriched.lean').write_text(head+n+q+'\nend Fit.Before\n')
