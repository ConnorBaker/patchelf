from paired import *
prior_suite=g/'operation-retention/original-load-tail/installed-unload/prewrite/combined-49b/suite'
a=(prior_suite/'soname.py').read_text()
# The same fourteen original commands, here using the new native instead of the evaluated 92d baseline.
q={'__name__':'__main__'};exec(a.replace("sp.run([selected,","sp.run([ed,").replace("put('selected-soname","put('new-soname"),q)
