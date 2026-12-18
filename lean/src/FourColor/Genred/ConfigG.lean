import FourColor.CfMap

/-!
# The new configurations G1 and G2

Flip-then-contract configurations: G1 replaces RSST 49, 52, 54, 56, 60, 85 and G2 replaces
RSST 369, 370 in the 619 list.  The programs end in the seed `[Y, R 2, Y]`, whose base edge is the
flipped edge, so the quiz is rooted on that edge: this is where the presentations find the parents.
The contract field is unused: `Genred.NotEmbedG` proves directly that neither embeds.
-/

namespace FourColor

/-- The configuration G1 (quiz root on the flipped edge v1-v3). -/
def cfG1 : Config := ⟨false, [], [.H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 2, .H, .R 5, .Y, .Y, .Y, .R 2, .Y]⟩

/-- The configuration G2 (quiz root on the flipped edge v2-v5). -/
def cfG2 : Config := ⟨false, [], [.H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 2, .H, .R 5, .Y, .Y, .Y, .R 2, .Y]⟩

/-- The configuration G3 (port configuration 154 without its step 12; hexagon-seed program). -/
def cfG3 : Config := ⟨false, [], [.H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 4, .H, .R 1, .H, .R 7, .H, .R 7, .Y, .Y, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩

/-- The configuration G4 (port configuration 205 without its step 18; hexagon-seed program). -/
def cfG4 : Config := ⟨false, [], [.H, .R 1, .H, .R 9, .H, .R 1, .H, .R 12, .H, .R 12, .Y, .Y, .R 9, .H, .R 1, .H, .R 10, .H, .R 10, .Y, .R 9, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 2, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩

end FourColor
