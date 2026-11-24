from pathlib import Path
import sys
previous,current,tail,output=map(Path,sys.argv[1:])
old=previous.read_text()
realize=old[old.index('def realize ('):old.index('def edit (')].replace('def realize (','private def residentRealize (')
output.write_text(current.read_text()+'\nnamespace Editor.Dynamic\nopen Acquisition Header\n'+realize+tail.read_text())
