set pagination off
set confirm off
set disable-randomization off
starti
python
import gdb, struct, json
from pathlib import Path
p=gdb.selected_inferior()
aux=dict(struct.iter_unpack('<QQ',Path('/proc/%d/auxv'%p.pid).read_bytes()))
wire=Path(gdb.current_progspace().filename).read_bytes()
entry=struct.unpack_from('<Q',wire,24)[0]
root=aux[9]-entry
phoff=struct.unpack_from('<Q',wire,32)[0]
stride,n=struct.unpack_from('<HH',wire,54)
programs=[struct.unpack_from('<IIQQQQQQ',wire,phoff+i*stride) for i in range(n)]
dynamic,=[v for v in programs if v[0]==2]
def inspect(stage):
    mem=lambda a,n:bytes(p.read_memory(root+a,n))
    maps=Path('/proc/%d/maps'%p.pid).read_text().splitlines()
    def prot(a):
        for row in maps:
            lo,hi=[int(x,16) for x in row.split()[0].split('-')]
            if lo<=root+a<hi:return row.split()[1]
    tags={}
    for tag,value in struct.iter_unpack('<QQ',mem(dynamic[3],dynamic[5])):
        if tag==0:break
        tags[tag]=value
    va=tags[5]-root if tags[5]>=root else tags[5]
    ix=tags.get(29,tags.get(15)); sz=tags[10]
    selected=mem(va,sz)[ix:].split(b'\0',1)[0].decode()
    print('PHASE ' +json.dumps(dict(stage=stage,selectedPool=va,poolRights=prot(va),path=selected,bss=mem(0x20010,8).hex(),oldPoolRights=prot(0x4b0),newPoolRights=prot(0x20018),dynamicRights=prot(0x1fd28))))
inspect('kernel')
gdb.execute('tbreak *%#x'%aux[9])
gdb.execute('continue')
inspect('entry')
end
quit
