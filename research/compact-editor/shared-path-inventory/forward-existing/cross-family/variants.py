from pathlib import Path
import sys,subprocess as sp
w=Path.cwd();repo=Path(sys.argv[1]);mode=sys.argv[2]
def old(p):return sp.check_output(['git','-C',repo,'show','d19257ac5:'+p]).decode()
p='editor/Editor/Dynamic.lean'; stock=old(p);new=(w/'cross-with-tails.lean').read_text()
def section(source,k,end):return source[source.index(k):source.index(end,source.index(k))]
def fuse(k,end):return section(new,k,end)
if mode in ('reflexivity','only-fold','only-final','indexed'):
 for k,end,active in [('private def assign (','/-- Defined object bytes',mode in ('only-fold','indexed')),('def realize (','def edit (',mode in ('only-final','indexed'))]:
    if active:stock=stock.replace(section(stock,k,end),fuse(k,end))
 if mode=='indexed':
    stock=stock.replace('let interpret (file : ByteArray)','let interpret (detached : Bool) (file : ByteArray)')
    a=stock.index('      let ws := windows v f file clean');b=stock.index('    throw "emitted ELF',a)
    sub=stock[a:b]; x,y=sub.split('      if h : keepPool = false')
    stock=stock[:a]+'      if detached then\n        if h : keepPool = false'+y.replace('\n        return','\n          return')+'      else\n'+'\n'.join('  '+line for line in x.rstrip().splitlines())+'\n'+stock[b:]
    stock=stock.replace('(interpret file f geom)','(interpret true file f geom)').replace('  interpret out fresh hf','  interpret false out fresh hf')
 Path(p).write_text(stock)
 for p in ['editor/proofs/FileRealization.lean','editor/proofs/Resident.lean']:
    isres=p.endswith('/Resident.lean')
    if isres and mode in ('only-fold','indexed') or not isres and mode in ('only-final','indexed'): val=(w/(Path(p).name+'.with')).read_text()
    else:val=old(p)
    if mode=='reflexivity' and isres:
        val=val.replace('namespace Resident\n','namespace Resident\nderiving instance ReflBEq for Role\n')
        a=val.index('    have reflRole :');b=val.index('    by_cases hs',a)
        val=val[:a]+val[b:];val=val.replace(',reflRole',',bne_self_eq_false')
        val=val.replace('bne_self_eq_false','beq_self_eq_true, bne')
    Path(p).write_text(val)
else:raise SystemExit('unknown mode')
