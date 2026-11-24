import PngPackage
example (src : ByteArray) (allowed : String) (eligible hint readable : ByteArray → Bool) :
    Option (CachedSource.Package src allowed (m := Id) eligible () hint readable) :=
  CachedSource.png src allowed eligible hint readable
