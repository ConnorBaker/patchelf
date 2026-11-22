"""Recreate comparison bodies, using the prior Git revision as the source of truth."""
from pathlib import Path
import subprocess
def previous(repo,work):
    def source(n):
        return subprocess.check_output(['git','-C',repo,'show','a98d3657d:lean/'+n+'.lean'],text=True)
    text=source('Patchelf/Elf/NeededSpelling')
    flags=source('Patchelf/CLI/Flags')
    def block(s,start,stop,old,new):
        return s[s.index(start):s.index(stop,s.index(start))].replace(old,new)
    defs='import Patchelf.CLI.Flags\nnamespace Patchelf.Elf.NeededReplacement\nopen ClassView StoredNeeded\n'
    defs+=block(text,'def spellingMaterials ','/-- Interpret each original dependency','def spellingMaterials (','def priorSpellingMaterials (')
    defs+='\nend Patchelf.Elf.NeededReplacement\nnamespace Patchelf.CLI\nopen Patchelf.Elf ClassView MappedPathSet\n'
    defs+=block(flags,'def definedPoolReads ','def restorePoolReaders','def definedPoolReads (','def priorDefinedPoolReads (')
    (work/'PriorBodies.lean').write_text(defs+'end Patchelf.CLI\n')
    clients='import PriorBodies\nnamespace Patchelf.Elf.NeededReplacement\nopen ClassView StoredNeeded\n'
    clients+=block(text,'def originalSpelling ','def foreignReplaceWithSpelling','spellingMaterials ','priorSpellingMaterials ').replace('def originalSpelling ','def priorOriginalSpelling ')
    clients+='end Patchelf.Elf.NeededReplacement\nnamespace Patchelf.CLI\nopen Patchelf.Elf\n'
    clients+=block(flags,'def moveOrdinaryPoolUsing ','/-- Ordinary DYNAMIC rows','definedPoolReads ','priorDefinedPoolReads ').replace('def moveOrdinaryPoolUsing ','def priorMoveOrdinaryPoolUsing ')
    (work/'PriorClients.lean').write_text(clients+'end Patchelf.CLI\n')
