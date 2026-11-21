from pathlib import Path
import hashlib,shutil,sys,subprocess,tempfile
q,loader,kit,results=map(lambda p:Path(p).resolve(),sys.argv[1:5])
def symbols(p):
    return subprocess.check_output(['readelf','-W','--symbols',p])
with tempfile.TemporaryDirectory() as temp:
    root=Path(temp)
    for name in ['a','b','c','lib']: (root/name).mkdir()
    shutil.copyfile(loader,root/'lib/ld-linux.so.2')
    (root/'lib/ld-linux.so.2').chmod(0o755)
    def install(name,variant): shutil.copyfile(kit/variant,root/name)
    install('b/libchoice.so','old.so')
    def observe(file):
        exe=root/'app'; shutil.copyfile(file,exe); exe.chmod(0o755)
        return tuple(subprocess.run([q,'-L',root,*args,exe],cwd=root,env={'LC_ALL':'C','PATH':'/usr/bin:/bin'},capture_output=True).returncode
                     for args in [[],['-E','LD_BIND_NOW=1']])
    for i,src,name,providers in [
        (0,'single','a/a',['c/a']), (1,'single','c/c',['a/c']), (2,'single',None,[]),
        (3,'single','c/VER_2',['a/VER_2','b/VER_2']), (4,'hold4','VER_2',['a/VER_2','b/VER_2']),
        (5,'hold4',None,[]), (6,'hold4',None,[]), (7,'hold4','b/VER_2',['a/VER_2']), (8,'single','a/VER_2',['c/VER_2'])]:
        f=results/f'result-{i}'; data=f.read_bytes()
        if name is None:
            assert data==b'sentinel'; print(i,'sentinel');continue
        for alt in providers:install(alt,'old.so')
        install(name,'both.so')
        before=observe(results/src);first=observe(f)
        install(name,'old.so');swapped=observe(f)
        (root/name).unlink();withdrawn=observe(f)
        assert (before,first,swapped,withdrawn)==((35,35),(88,88),(35,35),(127,127)),(i,before,first,swapped,withdrawn)
        assert symbols(results/src)==symbols(f)
        print(i,hashlib.sha256(data).hexdigest(),name,before,first,swapped,withdrawn)
        for alt in providers:(root/alt).unlink()
    install('a/VER_2','old.so'); install('c/VER_2','both.so')
    pair=[observe(results/f'result-{i}') for i in [8,3]]
    assert pair==[(35,35),(88,88)],pair
    print('unchanged installed providers; RUNPATH a and c',*pair)
