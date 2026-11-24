import Source
import Editor.ResolutionCache
open Editor Header Dynamic Joint
open private Image image Image.references Image.editReads Image.ps Image.ss Image.strtab Image.pool
  pathRetirement assign from Editor.Dynamic

#eval show IO Unit from do
  let dir := (← IO.getEnv "CACHE_CASE").get!
  let alternate ← IO.getEnv "CACHE_ALTERNATE"
  let b ← IO.FS.readBinFile (dir++"/"++alternate.getD "source")
  let ((pt,ps),(st,ss)) ← IO.ofExcept (readDirectory b)
  unless ps == programs && decide (format b = f) && b.size ≤ 196624 &&
    (f.read b 16 2).toOption == some 3 do throw (IO.userError "not the enrolled source layout")
  let some ns ← IO.ofExcept (namedNames? b) | throw (IO.userError "missing dynamic names")
  let desc ← IO.ofExcept (← ResolutionSearch.descriptor ns)
  let v ← IO.ofExcept (image b)
  let path ← IO.FS.readBinFile (dir++"/path")
  let req := setSearchPath false path
  let refs ← IO.ofExcept (Image.references v b)
  let rs ← IO.ofExcept (Image.editReads v b refs req)
  let clean ← IO.ofExcept (pathRetirement v b rs.2 refs req false)
  let (pool,_) ← IO.ofExcept (assign (format b) (emit (Image.pool v) clean) refs req false)
  let some mem := memorySupport b ps ss | throw (IO.userError "uninspected memory")
  let noteSpans := fileReaders ps mem.ranges ++ (ss.toList.filter (·.kind != 8)).map (·.file) ++
    (ps.toList.filter (fun p => p.kind != 1 && p.kind != 6)).map (·.file)
  if let some label := alternate then
    if label.startsWith "watch" then
      unless (← IO.ofExcept (ResolutionNote.inspect b)) == ⟨none,[]⟩ do throw (IO.userError "pre-existing note")
      let names ← IO.ofExcept (Section.stringTable b ss)
      let reached := 262592+(ResolutionNote.encode f desc).size
      let nextTable := ResolutionNote.aligned (reached+names.file.len+ResolutionNote.sectionName.size+1) 8
      let words := [(40,f.encode nextTable 8),(60,f.encode (ss.size+1) 2)]
      unless preserves b noteSpans words == (label == "watch61") do throw (IO.userError "second header permissions")
  for (note,body,s,spans) in [(true,ResolutionNote.encode f desc,mem,noteSpans),(false,pool,rs.1,rs.2)] do
    unless (sourcePlace note b body ps ss [⟨0,f.headerSize⟩,pt,st] s spans).isSome do throw (IO.userError "original-source qualification failed")
    let n := rows note*56
    let mode := if note then "cache" else "path"
    unless (f.read ⟨(f.encode 64 8).data.mapIdx fun j x => if spans.any (·.covers ⟨32+j,1⟩) then x else 0⟩ 0 8).toOption == some 0 &&
      clear s n && 262144+n+body.size < f.limit do throw (IO.userError "source resource fails")
    let choose := fun reads => freshPlace b body ps ss [⟨0,f.headerSize⟩,pt,st] s reads (if note then 4 else 1) none (if note then some 4 else none)
    let (pos,va,ws) ← IO.ofExcept (choose spans)
    let (neighbor,_,_) ← IO.ofExcept (choose (⟨32,1⟩::spans))
    let (same,_,_) ← IO.ofExcept (choose (⟨33,1⟩::spans))
    unless pos==262144+n && va==pos && same == pos && neighbor == pos+64 &&
      (Area.mk pos body.size).bytes (emit b ws) == body do throw (IO.userError "different storage or subscriber")
    unless spans.all (fun a => a.stop ≤ b.size) && preserves b spans ws &&
      preserves b spans [(32,f.encode 262144 8),(56,f.encode (rows note) 2)] do throw (IO.userError "original reader permissions")
    if alternate.isSome then
      IO.println s!"{alternate.get!} qualifies for {mode} placement at {pos}"
      continue
    let final ← IO.FS.readBinFile (dir++"/"++(if note then "cache" else "path-out"))
    let ((h,ph),_) ← IO.ofExcept (readDirectory final)
    unless h.pos == 262144 && ph.size == rows note && (Area.mk pos body.size).bytes final == body do throw (IO.userError "different final PHT/payload")
    if note then
      unless (← IO.ofExcept (ResolutionNote.inspect b)) == ⟨none,[]⟩ &&
        (← IO.ofExcept (ResolutionNote.inspect final)) == ⟨some (some desc),[desc]⟩ do throw (IO.userError "changed named or runtime note")
      let site ← IO.ofExcept (Section.namedEntry final ResolutionNote.sectionName)
      unless site.file.pos == pos && site.file.len == body.size && site.va == pos do throw (IO.userError "wrong named cache storage")
      let some carrier := ph.find? (·.kind == 4) | throw (IO.userError "absent NOTE")
      let worlds ← IO.ofExcept (ResolutionNote.mappedNotes final ph carrier)
      unless carrier.base == h.pos+7*56 && carrier.file.pos == pos && carrier.va == va && worlds.length == 5 &&
        worlds.all (· == body) do throw (IO.userError "wrong active cache carrier")
    IO.println s!"{mode}: payload={pos}+{body.size} PHT={h.pos} rows={ph.size} retained-low-byte={neighbor} next-byte={same}"
