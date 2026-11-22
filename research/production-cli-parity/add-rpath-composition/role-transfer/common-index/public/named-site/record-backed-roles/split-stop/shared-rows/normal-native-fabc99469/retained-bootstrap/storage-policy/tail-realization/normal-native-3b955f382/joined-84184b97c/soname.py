from paired import *
p=next(r.glob('research/**/template-election/public.py'));src=p.read_text().replace("[sdk/'lean','--run',runner,", "[impl,")
ns={'__name__':'native'};exec(compile(src,str(p),'exec'),ns)
w=d/'soname';w.mkdir();res=ns['public'](None,d/'previous',ed,r/'research/denotation/page-tail/soname/mixed/fixtures.tar.gz',w)
put('soname.json.gz',res)
