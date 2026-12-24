module

public section

/-!
# Changes that are not searched for

If a configuration is not D-reducible, `reduce_configs` looks for a contraction (`Plan/Search.lean`). It takes the change from here for the
configurations that also need counting, and for those where an edge is exchanged. A line starts with the number of a line of `FCT.Cfg.table`, and
countries are numbered as there. Any choice that passes the kernel checks may take their place.
-/
namespace FCT.Cfg

/-- The edges to contract, for the configurations that are proven reducible by counting -/
@[expose] def contractions : List (Nat × List (Nat × Nat)) := [
  (648, [(1, 11), (9, 13), (12, 13)]),
  (649, [(4, 16), (8, 17), (13, 17)]),
  (650, [(4, 19), (8, 18), (17, 18)]),
  (651, [(5, 17), (7, 19), (15, 17)])]

/-- The configurations that take an exchange (`FCT.Map.reducible_flip`): `(j, x, y)` puts a new edge between the two countries at the ends of the
edge `x` in place of `x`, and makes the two countries at the ends of `y` one. -/
@[expose] def exchanges : List (Nat × (Nat × Nat) × (Nat × Nat)) := [
  (640, (14, 17), (15, 18)),
  (641, (15, 18), (13, 14)),
  (645, (15, 17), (18, 19)),
  (647, (13, 15), (14, 16))]

end FCT.Cfg
