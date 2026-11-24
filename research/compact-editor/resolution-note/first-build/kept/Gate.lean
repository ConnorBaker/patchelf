theorem sameCacheGuard (keep debug : Bool) (earlier postDebug cache out : ByteArray)
    (skip : debug = false → postDebug = earlier) :
    (keep && earlier != out && ((keep && debug && earlier != postDebug) || cache != out)) =
    (keep && earlier != out && (earlier != postDebug || cache != out)) := by
  cases keep <;> cases debug <;> simp_all

#print axioms sameCacheGuard
