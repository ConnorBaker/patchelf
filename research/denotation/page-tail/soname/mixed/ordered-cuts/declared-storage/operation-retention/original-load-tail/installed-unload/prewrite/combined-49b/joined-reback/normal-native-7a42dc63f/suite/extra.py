from paired import *
f=prev/'native-extra.py';src=f.read_text()
start=src.index(';call="[lean,');end=src.index('\n',start)
assert "native" in (anchor/'extra.py').read_text()
src=src[:start]+src[end:];src=src.replace("ns['run'](editor.resolve(),None,[])","ns['run'](editor.resolve(),None,[],native=editor.resolve())")
scope={'__file__':str(f),'__name__':'current_native'};exec(compile(src,str(f),'exec'),scope);scope['run'](ed,o/'extra.json')
