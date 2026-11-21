import I386Process
open ClassLiteral GroupDispatch Patchelf.CLI
def testLiteral (dir : String) : IO Unit := do
  for label in ["original","7","8","1436","1440"] do
    for abi in ["Linux","SYSV"] do
      for order in [true,false] do
        let file := dir++"/"++label
        let dest := dir++"/literal"
        let sentinel := "unchanged".toUTF8
        IO.FS.writeBinFile dest sentinel
        let argv := command order "$ORIGIN/libs" abi dest file false
        let status ← _root_.main argv
        let actual ← IO.FS.readBinFile dest
        let expected ← IO.FS.readBinFile (file++"-"++abi)
        unless actual==expected && (status==0)==(actual != sentinel) do throw (IO.userError "wrong literal result")
        IO.println (label,abi,order,status,actual.size)
#eval (do let dir ← IO.getEnv "REVIEW_DIR"; testLiteral dir.get! : IO Unit)
