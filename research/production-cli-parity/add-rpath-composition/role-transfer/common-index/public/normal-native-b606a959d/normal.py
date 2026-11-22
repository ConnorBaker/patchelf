from paired import *
text=Path(__file__).with_name('paired.py').read_text()
old="rt=(d/'rev').read_text().strip()"
assert text.count(old)==1
scope=globals()|{'__name__':'selected_suite'}
exec(compile(text.replace(old,"rt='7a53c74723f3b0125bf7fb044e95654a0b43e1d4'"),'selected-suite.py','exec'),scope)
start=time.monotonic();scope['named']();(d/'named.seconds').write_text(str(round(time.monotonic()-start,3)))
