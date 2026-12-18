import GenF7
import GenF7E
/-! Writes the stub modules of the heptagon proof into the current directory, from the search records in records/:
odd (FourColorGeometry/Sym/F7O*) and even (FourColorGeometry/Sym/F7E*; this also runs every even part's target ladder
and Kempe search, JOBS at once, and caches rung + certificate in .cache/f7e/). Run from the build directory (build.sh step 3). -/
#eval GenFan.writeStubsF7 "."
#eval show IO Unit from do GenFan.writeStubsF7E "." (((← IO.getEnv "JOBS").bind String.toNat?).getD 3)
