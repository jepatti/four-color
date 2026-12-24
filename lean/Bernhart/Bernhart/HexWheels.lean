module

public import Bernhart.HexWords
public import Bernhart.Hex.Seven
public import Bernhart.Hex.NineAll

@[expose] public section

/-! # The hubs with seven and nine hexagons -/

namespace Bernhart
open List Fam.Color Wheels

/-- **The wheel of seven hexagons.** -/
theorem seven_hexagons : FCT.Map.Reducible (ofSizes [6, 6, 6, 6, 6, 6, 6]).conf :=
  reducible_hexes (n := 7) (by omega) rfl (lookB_sound (P := HexT 7) (fun w t h => hexT_of_extT (by omega) (gdB_sound w t h))
    (table_sound (fun w t h => hexT_of_extT (by omega) (gdB_sound w t h)) hexT_turn Hex7.rows)
    (show lookB Hex7.gd Hex7.n Hex7.N Hex7.T Hex7.ws _ = true by decide +kernel))

/-- **The wheel of nine hexagons.** -/
theorem nine_hexagons : FCT.Map.Reducible (ofSizes [6, 6, 6, 6, 6, 6, 6, 6, 6]).conf :=
  reducible_hexes (n := 9) (by omega) rfl (lookB_sound (P := HexT 9) (fun w t h => hexT_of_extT (by omega) (gdB_sound w t h))
    (table_sound (fun w t h => hexT_of_extT (by omega) (gdB_sound w t h)) hexT_turn Hex9.rows)
    (show lookB Hex9.gd Hex9.n Hex9.N Hex9.T Hex9.ws _ = true by decide +kernel))

end Bernhart
