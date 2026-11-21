import MixedPackage

#eval show IO Unit from do
  let files := ((← IO.getEnv "PACKAGE_DOMAIN_INPUTS").getD "").splitOn "\n"
  for file in files do
    let src ← IO.FS.readBinFile file
    let rename := VersionWord.Joint.coveredWorld src "libchoice.so".toUTF8 "VER_2".toUTF8 4096
    let publicRequest := Mixed.package src
    IO.println s!"{System.FilePath.mk file |>.fileName}: rename={rename.isOk}, combined={publicRequest.isOk}"
