import Patchelf.Elf.StackPlacement
open Patchelf.Elf.ClassView

/-- Enumerate every allowed page directly, independently checking each against
    every declared range. The production selector instead scans sorted claims. -/
def allPages (base page : Nat) (claims : Array Span) : Option Nat := Id.run do
  if page == 0 || base % page != 0 then return none
  let minimum := (65536+page-1)/page
  let upper := base/page
  return (List.range (upper-minimum)).findSome? fun k =>
    let lo := (upper-1-k)*page
    if claims.all (fun r => !(r.overlaps ⟨lo,page⟩)) then some lo else none

def compare (base page : Nat) (claims : Array Span) : IO Unit := do
  let actual := freeHeaderPage? base page claims
  let expected := allPages base page claims
  unless actual == expected do
    throw (IO.userError s!"base={base} page={page} ranges={repr claims} actual={actual} expected={expected}")

def main : IO Unit := do
  let mut count := 0
  for page in [1,3,16,4096,8192] do
    let min := (65536+page-1)/page*page
    for rooms in [0,1,2,4] do
      let base := min+rooms*page
      let starts := [min-1,min,min+1,base-page-1,base-page,base-page+1,base-1,base,base+1]
      let spans := starts.flatMap fun pos => [0,1,page-1,page,page+1,4*page].map (Span.mk pos)
      compare base page #[]
      count := count+1
      for a in spans do
        for b in spans do
          compare base page #[a,b]
          count := count+1
  for (base,page) in [(65535,1),(65536,0),(65537,4096)] do
    compare base page #[]
    count := count+1
  IO.println s!"{count} actual sorted scans equal independent exhaustive page selection"
