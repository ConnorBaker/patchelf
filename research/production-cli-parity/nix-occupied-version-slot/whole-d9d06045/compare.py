"""Compare enrolled complete suite observations; operands are old/new receipt JSON."""
import json, pathlib, sys
old, new = [json.loads(pathlib.Path(p).read_text()) for p in sys.argv[1:]]
differences = []

def compare(a, b, path):
    if type(a) != type(b):
        differences.append([path, a, b])
    elif isinstance(a, dict):
        for key in sorted(a.keys() | b.keys()):
            if key not in a or key not in b:
                differences.append([path + '/' + key, a.get(key), b.get(key)])
            else:
                compare(a[key], b[key], path + '/' + key)
    elif isinstance(a, list):
        if len(a) != len(b):
            differences.append([path, a, b])
        else:
            for i, (x, y) in enumerate(zip(a, b)):
                compare(x, y, path + '/' + str(i))
    elif a != b:
        differences.append([path, a, b])

for field in ['official_counts', 'official', 'local_counts', 'local', 'property',
              'abi', 'composition_by_writer', 'supplement']:
    compare(old[field], new[field], field)
print(json.dumps(dict(oldSource=old['source'], newSource=new['source'],
                     differences=differences), indent=2))
