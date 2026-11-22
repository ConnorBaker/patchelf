from pathlib import Path
def driver(source):
    start=source.index('def selectStored ')
    end=source.index('def flagFile ',start)
    select=source[start:end].replace('def selectStored (a : FlagArgs) (opts : Options)','def selectOn (raw : ByteArray) (dest file : String) (keep : Bool) (a : FlagArgs) (cfg : Options)').replace('  match alternative with','  let opts := {cfg with consumers := [PackageSet.observe raw]}\n  match alternative with').replace('ordinaryFlagInput a opts path input fun why','StructuralSet.ordinary a raw dest file keep opts rfl path input fun why').replace('| none => ordinaryFlagInput a opts path input','| none => StructuralSet.ordinary a raw dest file keep opts rfl path input throw')
    start=source.index('def runFlags ')
    run=source[start:source.index('end Patchelf.CLI',start)]
    run=run.replace('def runFlags (args : List String)','def routedFlags (raw : ByteArray) (dest file : String) (keep : Bool) (args : List String)').replace('    (consumers : System.FilePath → List FileConsumer := fun _ => [])\n','').replace('flagFile a { opts with consumers := consumers path } path (alternative path)','selectOn raw dest file keep a opts path (← IO.FS.readBinFile path) (alternative path)')
    return 'import PublicCut\nnamespace Patchelf.CLI\nopen Patchelf.Elf\n'+select+run+'end Patchelf.CLI\n'
if __name__=='__main__':
    import sys
    Path(sys.argv[2]).write_text(driver(Path(sys.argv[1]).read_text()))
