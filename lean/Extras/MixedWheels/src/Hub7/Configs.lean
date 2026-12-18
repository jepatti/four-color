import FourColorGeometry.MW.MWProg

/-! # Hub 7 ringed by pentagons and hexagons: the eight wheels (both orientations) that need their own check

Mayer A10 (Winn, Heesch): a vertex of degree 7 whose neighbors all have degree 5 or 6 is reducible unless it has
at most one pentagon neighbor or exactly two non-adjacent ones. All other words are covered by the block-word,
gap-wheel and two-hexagon theorems except these, listed up to rotation (each starts with a hexagon). -/

namespace FourColor.Hub7
open FourColor

def hW1 : Config := ⟨false, [0], MW.mwProg [false, false, false, true, false] true⟩  -- 6555656
def hW2 : Config := ⟨false, [0], MW.mwProg [false, false, false, true, true] false⟩  -- 6555665
def hW3 : Config := ⟨false, [0], MW.mwProg [false, false, false, true, true] true⟩   -- 6555666
def hW4 : Config := ⟨false, [0], MW.mwProg [false, false, true, false, true] false⟩  -- 6556565
def hW5 : Config := ⟨false, [0], MW.mwProg [false, false, true, false, true] true⟩   -- 6556566
def hW6 : Config := ⟨false, [0], MW.mwProg [false, false, true, true, true] false⟩   -- 6556665
def hW7 : Config := ⟨false, [0], MW.mwProg [false, false, true, true, false] true⟩   -- 6556656
def hW8 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, false] true⟩   -- 6565656


end FourColor.Hub7
