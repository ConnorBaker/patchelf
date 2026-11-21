  let duplicate := {v with sections:=#[symtab,symtab]}
  let pair ← IO.ofExcept (ownerWords duplicate src src.size #[moved])
  let repeated ← IO.ofExcept (transportOwners duplicate src src #[moved])
  unless pair.length==2 && pair.map Prod.fst==[word,word] && repeated==emit src pair do
    throw (IO.userError "duplicate section occurrence lost")
  IO.println ("duplicate",pair.length,word.pos)
  let second ← IO.ofExcept (f.put src f.symbol (base+f.symbol.size) .link idx)
  let bad ← IO.ofExcept (f.put second f.symbol (base+f.symbol.size) .info 1)
  match transportOwners v bad ByteArray.empty #[moved],transportOwners v bad bad #[moved] with
  | .error x,.error y =>
    unless x==s!"value or location out of range for {repr Slot.value}" && y=="unhandled symbolic reference to moved storage" do
      throw (IO.userError "error priority changed")
    IO.println ("short-vs-regular",x,y)
  | _,_ => throw (IO.userError "expected both refusals")
  for tag in [15,29] do
    for page in [4096,8192] do
      match insertDynamicString src "$ORIGIN/libs".toUTF8 tag false none page false with
      | .ok out =>
        unless page==4096 && out.size==11424 do throw (IO.userError "unexpected publication geometry")
        IO.println (tag,page,out.size)
      | .error msg =>
        unless page==8192 do throw (IO.userError msg)
        IO.println (tag,page,msg)
  let unowned ← IO.ofExcept (f.put src f.symbol base .link 0)
  let empty ← IO.ofExcept (ownerWords v unowned unowned.size #[moved])
  let equal ← IO.ofExcept (transportOwners v unowned unowned #[moved])
  unless empty.isEmpty && equal==unowned do throw (IO.userError "empty schedule changed the buffer")
  let actual ← IO.ofExcept (insertDynamicString unowned "$ORIGIN/libs".toUTF8 29 false none 4096 false)
  IO.println ("zero-owner",empty.length,actual.size)
