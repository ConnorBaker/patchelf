"""Recreate the verified package from its predecessor plus changed source pins."""
from pathlib import Path
import os,json,shutil,subprocess,sys,tempfile
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as temp:
 base=Path(temp); package=base/'virtual';shutil.copytree(here.parent/'virtual',package)
 (base/'e24').symlink_to(here.parent/'e24',target_is_directory=True)
 shutil.copy2(here/'SectionSupport.lean',package/'source/SectionSupport.lean')
 pins=json.loads((package/'sources.json').read_text());pins.update(json.loads((here/'changed-pins.json').read_text()))
 (package/'sources.json').write_text(json.dumps(pins))
 subprocess.run([sys.executable,package/'replay.py',*sys.argv[1:]],check=True)
