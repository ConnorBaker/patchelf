import Cli
open Cli

def testCmd : Cmd := `[Cli|
  testCmd NOOP; ["0.1"]
  "patchelf option-grammar comparison"
  FLAGS:
    "print-rpath"; "request a print"
    "set-rpath" : String; "request a new path"
  ARGS:
    ...inputs : String; "input names"
]

def main (args : List String) : IO UInt32 := do
  if let "call-validate" :: rest := args then return ← testCmd.validate rest
  match testCmd.process args with
  | .error (_, e) => IO.println ("reject " ++ e)
  | .ok (_, p) =>
    IO.println s!"accept {p.hasFlag "print-rpath"} {(p.flag? "set-rpath").map (fun f => f.as! String)} {p.variableArgsAs! String}"
  return 0
