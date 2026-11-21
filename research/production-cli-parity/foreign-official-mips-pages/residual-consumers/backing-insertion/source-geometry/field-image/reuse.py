from pathlib import Path as P
r=next(p for p in P(__file__).resolve().parents if p.name=='production-cli-parity')
def cut(file,start,end):
 s=(r/file).read_text();return s[s.index(start):s.index(end,s.index(start)+1)]
old='path-insertion'
o=cut(f'{old}/ordered/Ordered.lean','private abbrev digitByte','/-- Each successfully fitted')
o=o[:o.index("/-- The old range loops")]+o[o.index("private theorem start_le"):]
p=cut(f'{old}/PoolRead.lean','/-- The single move','private theorem locate_end')
a=cut(f'{old}/source-stage/SourceStage.lean','structure Assignment','structure PathPlacement')
sp=(P(__file__).resolve().parent.parent/'Splice.lean').read_text();sp=sp[sp.index('def splice'):sp.index('theorem roomSplice')]
rscan=(r/'mips-runtime-debug/source-compaction-rows/MipsRowScan.lean').read_text();rscan=rscan[rscan.index('private theorem scanUntil'):rscan.index('end Patchelf.Elf')]
refs=cut(f'{old}/Insertion.lean','theorem retained_pool_read','/-- Carry the source occurrence')
P('Prior.lean').write_text('import Patchelf.Elf.ClassPlacement\nopen Patchelf Elf ClassView\nnamespace Fields\nderiving instance DecidableEq, ReflBEq, LawfulBEq for Slot\n'+o+p+a+sp+rscan+refs+'end Fields\n')
