"""Produce both the matched in-module specialization and the independently compilable trial from one patch."""
def code(source):
    start = source.index("def role (")
    end = source.index("def stored (", start)
    old = source[start:end]
    readers = old.replace("(counted : Option ByteArray := none) :", "(counted : Option ByteArray := none)\n    (relocate : Nat → Option Nat := fun _ => none) :")
    readers = readers.replace("      fixed := (← rowAt keep,(← rowAt i).bytes src)::fixed", """      let into ← rowAt keep
      let bytes := (← rowAt i).bytes src
      let data ← match relocate row.1 with
        | none => pure bytes
        | some value => f.put bytes f.dynamic 0 .value value
      fixed := (into,data)::fixed""").replace("symbolFields counted\n","symbolFields counted relocate\n")
    begin = source.index("def moveRawPool ")
    stop = source.index("def retainsCounted ",begin)
    mover = source[begin:stop]
    lo = mover.index("  let mut rows := []")
    hi = mover.index("  let mut symbolWords",lo)
    mover = mover[:lo]+mover[hi:]
    oldp = "  let p ← prepare src source (if force then 15 else 29) true false cells (symbolWords.map Prod.fst)"
    mover = mover.replace(oldp, oldp+""" none fun t =>
    if t == 5 then some address else if t == 10 then some payload.size else none""")
    mover = mover[:mover.index("  let reads := ")]
    mover = mover.replace("def moveRawPool ", "def placement ", 1).replace(
        "Except String ByteArray := do", "Except String (Span × Nat × Words × List Span) := do", 1)
    mover += """  let picked := p.sites.toList.map fun site => (site,base.pool.size)
  return (area,address,PathIndex.words f picked ++ p.fixed ++ words,p.reads)

def moveRawPool (src : ByteArray) (source : PathNameSource) (raw : ByteArray)
    (force : Bool) : Except String ByteArray := do
  let (_,_,ws,reads) ← placement src source raw force
  let originalOwners ← ownedSectionSymbols src
  let result ← DynamicRows.write src ws reads
  need (originalOwners == (← ownedSectionSymbols result)) "final allocated symbol meaning changed"
  return result

"""
    merged = source[:start]+readers+source[end:begin]+mover.replace("Nat × Words × List Span","Nat × StoredNeeded.Words × List Span")+source[stop:]
    return readers, mover, merged

def owners(source):
    name = 'def ownedSectionSymbols '
    old = source[source.index(name):source.index('/-- Source-zero gap')]
    header = old[:old.index(' := do')]
    impl = old.replace(header, 'def ownersAt (v : View) (field : Schema → Nat → Slot → Nat) : Except String ' + header.split(' : Except String ')[1], 1)
    impl = impl.replace('  let v ← view src\n','').replace('f.field src ', 'field ')
    return ('import SingleSource\nimport IndexInput\nopen Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image\n'
            'namespace SingleSource\n'+impl+
            'theorem originalOwners : ownedSectionSymbols b = (view b >>= fun v => ownersAt v (v.format.field b)) := rfl\n'
            'end SingleSource\n')

def readability(source):
    body = source[source.index('private def refAt'):source.index('private theorem filterCongr')]
    return ('import SingleSource\nopen Patchelf Elf ClassView MappedPathSet PoolSource\n'
            'namespace SingleSource.Resolve\nabbrev Row := Nat × Nat\nabbrev Rows := Array Row\n'
            +body.replace('private def refAt','def refAt')+'end SingleSource.Resolve\n')
