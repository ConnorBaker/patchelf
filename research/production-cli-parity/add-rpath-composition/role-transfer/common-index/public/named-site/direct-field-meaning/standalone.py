from pathlib import Path
def build(lib,w,source=None):
 p=Path(__file__).resolve().parent
 def between(text,first,last):return text[text.index(first):text.index(last)]
 prod=(lib/'Patchelf/Elf/MappedPathSet.lean').read_text()
 flags=(lib/'Patchelf/CLI/Flags.lean').read_text()
 raw=(source or p/'Singleton.lean').read_text()
 frame=between(prod,'  let mut reads := []','  return (site.toArray,fixed,reads)')
 prep=between(prod,'def prepare (src','def storedFromPlan')
 prep=prep.replace('def prepare (src','def prepareDirect (src')
 for linked in ['true','false']:
  prep=prep.replace(f'role src v r {linked} tag protectPools retainAbsent mutableFields symbolFields counted',f'withFrame src v r {linked} tag protectPools mutableFields symbolFields')
 prep=prep.replace('(retainAbsent : Bool := false) ','').replace(' (counted : Option ByteArray := none)','')
 whole=(raw+'\nnamespace DirectField\n'+'''def withFrame (src : ByteArray) (v : View) (r : PathNameRole) (linked : Bool) (tag : Nat)
    (protectPool : Bool) (mutableFields symbolFields : List Span) := do
  let f := v.format
  let (site,tags,keep) ← pathsFor src v r linked tag
'''+frame+'  return (site,tags,keep++reads)\n\n'+prep+
 between(flags,'def storedRoleAppend (','def flagFile (').replace('def storedRoleAppend (','def ordinary (').replace('← prepare src s 29','← prepareDirect src s 29')+'end DirectField\n')
 (w/'Direct.lean').write_text(whole)
