import FourColorGeometry.Sym.FrK
import FourColorGeometry.Sym.Join
import GenFr
/-! Franklin's wheel: the extension automaton `V0`, the contract-word automaton `Vall`, and the forward / backward
tables linking them to the trace automata `FrK.W` / `FrK.G` of the Kempe certificate. The definitions are built by
the generator command below while Lean elaborates this module (generators/GenFr.lean, `symDataText`); every fact
used about them is checked by the kernel. -/
fr_sym_data
