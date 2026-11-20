def adapt(n,s):
 read='(read : IO.FS.readBinFile path w₀ = .ok src w₁)'
 adm='(publication : PublicationSource src)'
 if n=='InsertionOutput':
  s=s.replace(read,read+' '+adm).replace('w₀ w₁ read v refs','w₀ w₁ read publication v refs')
 if n=='Bound':
  s=s.replace('s.parsed.elf.findIdxByName ResolutionCache.sectionName.toUTF8 = none','ResolutionCache.removalIndex s.bytes s.parsed.elf = .ok none')
 if n=='Insertion':
  s=s.replace('abbrev requestBytes','''/-- The native publication shortcut requires absence of a loader-visible package cache on the source. -/
abbrev PublicationSource (src : ByteArray) : Prop :=
  (src[4]? == some 1 || src[5]? == some 2) = false ∧
  (ClassView.view src >>= (·.runtimeCacheNotes src)).toOption.any List.isEmpty = true

abbrev requestBytes''').replace(read,read+' '+adm)
  s=s.replace('FlagArgs.has, replaceForeignNeeded,', 'FlagArgs.has, replaceForeignNeeded, publishPathOrNeeded, publication.1, publication.2,').replace('read parsed valid','read publication parsed valid')
 if n in ('TypedPublication','Publication'):
  s=s.replace(read,read+' '+adm).replace('w₀ w₁ read _ _','w₀ w₁ read publication _ _')
 if n in ('LiteralOutput','PerRunOutput'):
  s=s.replace('(source : (parse src).isOk = true)',adm+' (source : (parse src).isOk = true)')
  s=s.replace('read source (by','read publication source (by').replace('reached source validation','reached publication source validation')
 if n=='JointOrdinarySource':
  s=s.replace('  loadType :','  publication : PublicationSource src\n  loadType :').replace('  let a ← readOrdinary src','  let publication ← verify (P := PublicationSource src) "native RUNPATH publication requires absence of mapped cache notes"\n  let a ← readOrdinary src').replace('machine.down,fun _ hs','machine.down,publication.down,fun _ hs')
 if n=='NativePublic':
  s=s.replace('reached meaning.sourceParsed','reached j.publication meaning.sourceParsed')
 return s
