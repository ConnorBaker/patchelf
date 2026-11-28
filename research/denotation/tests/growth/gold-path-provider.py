"""Second LIBDEP_1.0 provider, installed under the appended directory of gold case 11."""
import os
from pathlib import Path
import shutil
import struct
import subprocess as sp

HERE = Path(__file__).resolve().parent


def check(work, small, broad, stock, first, rows, env):
    pkg = work/'installation'
    pkg.mkdir()
    relative = 'r'*197
    request = '$ORIGIN/'+relative
    assert len(os.fsencode(request)) == 205
    late = pkg/relative/first.name
    late.parent.mkdir()
    version = work/'provider.map'
    version.write_text('LIBDEP_1.0 { global: dep_value; local: *; };\n')
    sp.run(['cc','-shared','-fPIC','-Wl,-soname,'+first.name,'-Wl,--version-script='+str(version),
            '-x','c','-','-o',late],input=b'int dep_value(void){return 73;}\n',check=True)
    matched = work/'client'
    sp.run(['c++','-O0','-pie','-fPIE','-fuse-ld=gold','-Wl,-z,max-page-size=0x4000',
            HERE/'gold-root-client.cpp','-L'+str(stock.parent),'-ldep','-Wl,-rpath,'+str(first.parent),'-o',matched],check=True)

    for role,original in [('stock',stock),('compiled reader',matched)]:
        dynamic = sp.check_output(['readelf','-Wd',original],text=True).splitlines()
        flags = [line.strip() for line in dynamic if any(tag in line for tag in ('(FLAGS)','(FLAGS_1)','(BIND_NOW)'))]
        print(role,'original dynamic flags:',*flags,sep='\n  ')

    def live(file, provider, value):
        for settings in ({},{'LD_BIND_NOW':'1'}):
            r = sp.run([file],cwd='/',env=env | settings | {'LD_DEBUG':'bindings'},capture_output=True)
            if provider is None:
                assert r.returncode==127 and first.name.encode() in r.stderr
                continue
            assert r.returncode==0 and r.stdout==str(value).encode(), r
            assert any(os.fsencode(provider) in l and b"`dep_value' [LIBDEP_1.0]" in l for l in r.stderr.splitlines())
            rline = [l for l in r.stderr.splitlines() if l.startswith(b'ROOT ')]
            if rline:
                [(_,root,size,pool,index,low,path)] = [l.split(maxsplit=6) for l in rline]
                assert int(low)==int(size)%256 and path==sp.check_output([broad,'--print-rpath',file]).strip()
                observation = int(root,16),int(size),int(pool,16),int(index),int(low)
            else:
                observation = None
        return observation if provider else None

    def edit(tool, src, dst, op, arg, yes):
        dst.write_bytes(b'CANARY')
        r = sp.run([tool,'--print-rpath',op,arg,'--output',dst,src],capture_output=True)
        assert r.stdout == sp.check_output([broad,'--print-rpath',src]) and (r.returncode==0)==yes, r
        if yes:
            dst.chmod(0o755)
        else:
            assert dst.read_bytes()==b'CANARY'

    old = sp.check_output([broad,'--print-rpath',stock]).strip()
    assert old==os.fsencode(first.parent)
    published = [pkg/'stock',pkg/'client']
    for src,out in zip([stock,matched],published):
        edit(small,src,work/'rejected','--add-rpath',request,False)
        edit(broad,src,out,'--add-rpath',request,True)
        assert sp.check_output([broad,'--print-rpath',out]).strip()==old+b':'+os.fsencode(request)
        live(src,first,42)
        live(out,first,42)

    # Alter only the nonloaded static spelling. The client has already compiled its reference.
    raw = bytearray(matched.read_bytes())
    _,sects = rows(raw)
    ss = [s for _,s in sects]
    tab, = [s for s in ss if s[1]==2]
    names = ss[tab[6]]
    [pos] = [p for p in range(tab[4],tab[4]+tab[5],24)
             if raw[names[4]+struct.unpack_from('<I',raw,p)[0]:][:9]==b'_DYNAMIC\0']
    at = names[4]+struct.unpack_from('<I',raw,pos)[0]
    assert all(not(p[2]<=at<p[2]+p[5]) for _,p in rows(raw)[0] if p[0]==1)
    def name_changed(source, out):
        original = source.read_bytes()
        assert original[at:at+9]==b'_DYNAMIC\0'
        out.write_bytes(original[:at]+b'X'+original[at+1:])
        out.chmod(0o755)
    renamed = work/'renamed'
    name_changed(matched,renamed)
    oldobs = live(matched,first,42)
    assert live(renamed,first,42)==oldobs
    for tool in [small,broad]: edit(tool,renamed,work/'rejected','--add-rpath',request,False)
    newobs = live(published[1],first,42)
    assert oldobs[0]==newobs[0] and all(a!=b for a,b in zip(oldobs[1:],newobs[1:]))
    name_changed(published[1],pkg/'renamed')
    assert live(pkg/'renamed',first,42)==newobs

    first.rename(work/'parked')
    live(stock,None,None)
    live(matched,None,None)
    for path in published: live(path,late,73)
    moved = work/'relocated'
    pkg.rename(moved)
    late = moved/relative/first.name
    moved_apps = [moved/p.name for p in published]
    for path in moved_apps: live(path,late,73)
    late.rename(work/'withdrawn')
    for path in moved_apps: live(path,None,None)
    (work/'withdrawn').rename(late)
    (work/'parked').rename(first)
    for path in moved_apps: live(path,first,42)
    nextdir = moved/'release'
    nextdir.mkdir()
    for tool in [small,broad]:
        out = moved/'next'
        edit(tool,moved_apps[1],out,'--set-rpath','$ORIGIN/release',True)
        live(out,None,None)
        link = nextdir/first.name
        shutil.copyfile(late,link)
        obs = live(out,link,73)
        assert obs==newobs
        link.unlink()
    # At st_name == sh_size-1 the name is empty; at sh_size the name is invalid.
    # Neither is a reason to reject a spelling that fits without changing DYNAMIC.
    assert raw[names[4]+names[5]-1] == 0
    link = nextdir/first.name
    shutil.copyfile(late,link)
    for index in [names[5]-1,names[5]]:
        variant = bytearray(raw)
        struct.pack_into('<I',variant,pos,index)
        src = moved/'name-control'
        src.write_bytes(variant)
        src.chmod(0o755)
        assert live(src,first,42)==oldobs
        outputs = [moved/'prior-fit',moved/'comparison-fit']
        for tool,out in zip([small,broad],outputs):
            edit(tool,src,out,'--set-rpath','$ORIGIN/release',True)
            assert live(out,link,73)==oldobs
        assert outputs[0].read_bytes()==outputs[1].read_bytes()
    print('gold _DYNAMIC (root, size, pool, index, fixed low byte)',oldobs,'->',newobs)
    return late
