"""Exercise Lean's actual print reader and the original installed glibc bootstrap."""
import hashlib, struct, subprocess
from pathlib import Path

ORIGINAL = Path('/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1')
WANTED = b'$ORIGIN/../lib'
BASH = Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
def cases(stage, lean_env, source=ORIGINAL, bash=BASH):
    b = source.read_bytes()
    sha = lambda x: hashlib.sha256(x).hexdigest()
    assert sha(bash.read_bytes())=='7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'
    assert sha(b)=='564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1'
    phoff = struct.unpack_from('<Q',b,32)[0]
    step,count=struct.unpack_from('<HH',b,54)
    ph = [struct.unpack_from('<II6Q',b,phoff+i*step) for i in range(count)]
    di, = [i for i,h in enumerate(ph) if h[0]==2]
    rx, = [i for i,h in enumerate(ph) if h[0]==1 and h[2]==0]
    _,_,pos,va,_,size,_,_=ph[di]
    assert (pos,va,size)==(196120,261656,416)
    source_rows=[]
    for at in range(pos,pos+size,16):
        t,n=struct.unpack_from('<QQ',b,at)
        if t==0:break
        source_rows.append((t,n))
    ids=dict(source_rows);old_pool=ids[5];old_size=ids[10]
    assert old_pool+old_size<=ph[rx][5] and len(source_rows)==20
    pool=b[old_pool:old_pool+old_size]+WANTED+b'\0'
    pool_at=(ph[rx][5]+7)&~7; duplicate=(pool_at+len(pool)+7)&~7
    def make(rows,separate):
        out=bytearray(b)
        current=duplicate if separate else pos
        end=duplicate+size if separate else pool_at+len(pool)
        assert end <= min(h[2] for h in ph if h[0]==1 and h[2]>0)
        assert not any(b[pool_at:end])
        struct.pack_into('<QQ',out,phoff+step*rx+32,end,end)
        out[pool_at:pool_at+len(pool)]=pool
        complete=[(t,pool_at if t==5 else len(pool) if t==10 else n) for t,n in source_rows]+rows
        table=b''.join(struct.pack('<QQ',t,n) for t,n in complete)
        assert len(table)<=size
        out[current:current+size]=table.ljust(size,b'\0')
        if separate:
            struct.pack_into('<QQQ',out,phoff+di*step+8,current,current,current)
        return bytes(out)
    records=[]
    for name,rows,split,printed,boot,pt,rc,why in [
      ('original',[],False,'',[],[],0,''),
      ('after-null',[(0,37),(15,old_size),(29,old_size)],False,'',[],[],0,''),
      ('empty-active',[(15,0),(0,0)],False,'',[(15,0)],[(15,0)],127,'info[DT_RPATH] == NULL'),
      ('duplicate-rpath',[(15,0),(15,old_size),(0,0)],False,WANTED.decode(),[(15,0),(15,old_size)],[(15,0),(15,old_size)],127,'info[DT_RPATH] == NULL'),
      ('both-modes',[(15,old_size),(29,0),(0,0)],False,'',[(15,old_size),(29,0)],[(15,old_size),(29,0)],127,'info[DT_RUNPATH] == NULL'),
      ('separate-owner',[(15,old_size),(0,0)],True,WANTED.decode(),[],[(15,old_size)],0,'')]:
        image=b if name=='original' else make(rows,split)
        path=stage/name;path.write_bytes(image);path.chmod(0o700)
        outcome=subprocess.run(['lean','--run','ObserveBootstrap.lean',path,str(pos),str(size)],cwd=stage,env=lean_env,check=True,capture_output=True,text=True)
        start=duplicate if split else pos
        assert outcome.stdout.rstrip()==f'{start}:{pt}|{pos}:{boot}|(some {printed})',(name,outcome.stdout)
        native=subprocess.run([path,'--version'],env={'PATH':'/usr/bin:/bin','LC_ALL':'C'},timeout=5,capture_output=True,text=True)
        assert native.returncode==rc and (why in native.stderr if why else '2.44' in native.stdout),(name,native.returncode,native.stdout,native.stderr)
        guest=subprocess.run([path,bash,'--noprofile','--norc','-c','printf "%d\\n" "$((21+21))"'],
            env={'PATH':'/usr/bin:/bin','LC_ALL':'C'},timeout=5,capture_output=True,text=True)
        assert guest.returncode==rc and (why in guest.stderr if why else guest.stdout=='42\n')
        records.append({'case':name,'bash_exit':guest.returncode,'bash_stdout':guest.stdout.strip(),'bash_stderr':guest.stderr.strip(),'sha256':sha(image),'observation':outcome.stdout.rstrip(),'exit':native.returncode,'stderr':native.stderr.rstrip(),'stdout_first_line':native.stdout.splitlines()[:1]})
    return records
