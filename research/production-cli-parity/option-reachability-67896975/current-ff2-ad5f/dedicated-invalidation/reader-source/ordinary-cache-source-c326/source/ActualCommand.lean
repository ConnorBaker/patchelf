import OrdinaryCacheSource
 def main (args : List String) : IO Unit :=
  Patchelf.CLI.flagFile MipsRemoval.args (MipsRemoval.opts (args==["debug"])) "INPUT"
