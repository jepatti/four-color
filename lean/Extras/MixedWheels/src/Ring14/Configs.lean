import FourColorGeometry.MW.MWProg

/-! # Wheels up to ring 14 with two or more odd pentagon runs

The fifty-one wheels (hub ringed by pentagons and hexagons, ring size at most 14) that none of the families of this
package covers: two or more odd runs of pentagons, hubs 5 to 11. Each is listed once, up to rotation and reflection,
starting with a hexagon. Each is D-reducible; `Ring14.Main` checks this by bulk certificates. The only other wheel
up to ring 14 that this package leaves open, the all-hexagon wheel 7:6^7, is not D-reducible and is not covered. No statement is made
for larger rings. -/

namespace FourColor.Ring14
open FourColor

def hW1 : Config := ⟨false, [0], MW.mwProg [false, true, true] false⟩  -- 65665 (hub 5, ring 8)
def hW2 : Config := ⟨false, [0], MW.mwProg [false, true, false, true] false⟩  -- 656565 (hub 6, ring 9)
def hW3 : Config := ⟨false, [0], MW.mwProg [false, true, true, true] false⟩  -- 656665 (hub 6, ring 10)
def hW4 : Config := ⟨false, [0], MW.mwProg [true, false, true, true] false⟩  -- 665665 (hub 6, ring 10)
def hW5 : Config := ⟨false, [0], MW.mwProg [false, true, true, true, true] false⟩  -- 6566665 (hub 7, ring 12)
def hW6 : Config := ⟨false, [0], MW.mwProg [true, false, true, true, true] false⟩  -- 6656665 (hub 7, ring 12)
def hW7 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, false, false] false⟩  -- 65656555 (hub 8, ring 11)
def hW8 : Config := ⟨false, [0], MW.mwProg [false, true, true, true, false, false] false⟩  -- 65666555 (hub 8, ring 12)
def hW9 : Config := ⟨false, [0], MW.mwProg [true, false, true, true, false, false] false⟩  -- 66566555 (hub 8, ring 12)
def hW10 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, true, false] false⟩  -- 65656655 (hub 8, ring 12)
def hW11 : Config := ⟨false, [0], MW.mwProg [false, true, true, false, true, false] false⟩  -- 65665655 (hub 8, ring 12)
def hW12 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, false, true] false⟩  -- 65656565 (hub 8, ring 12)
def hW13 : Config := ⟨false, [0], MW.mwProg [false, true, true, false, false, false, false] false⟩  -- 656655555 (hub 9, ring 12)
def hW14 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, false, false, false] false⟩  -- 656565555 (hub 9, ring 12)
def hW15 : Config := ⟨false, [0], MW.mwProg [false, false, false, true, true, false, false] false⟩  -- 655566555 (hub 9, ring 12)
def hW16 : Config := ⟨false, [0], MW.mwProg [false, false, true, false, true, false, false] false⟩  -- 655656555 (hub 9, ring 12)

def hW17 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, true, true] false⟩  -- 65656665 (hub 8, ring 13)
def hW18 : Config := ⟨false, [0], MW.mwProg [false, true, true, false, true, true] false⟩  -- 65665665 (hub 8, ring 13)
def hW19 : Config := ⟨false, [0], MW.mwProg [false, true, true, true, true, true] false⟩  -- 65666665 (hub 8, ring 14)
def hW20 : Config := ⟨false, [0], MW.mwProg [true, false, true, true, true, true] false⟩  -- 66566665 (hub 8, ring 14)
def hW21 : Config := ⟨false, [0], MW.mwProg [true, true, false, true, true, true] false⟩  -- 66656665 (hub 8, ring 14)
def hW22 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, true, false, false] false⟩  -- 656566555 (hub 9, ring 13)
def hW23 : Config := ⟨false, [0], MW.mwProg [false, true, true, false, true, false, false] false⟩  -- 656656555 (hub 9, ring 13)
def hW24 : Config := ⟨false, [0], MW.mwProg [false, true, true, true, true, false, false] false⟩  -- 656666555 (hub 9, ring 14)
def hW25 : Config := ⟨false, [0], MW.mwProg [true, false, true, true, true, false, false] false⟩  -- 665666555 (hub 9, ring 14)
def hW26 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, false, true, false] false⟩  -- 656565655 (hub 9, ring 13)
def hW27 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, true, true, false] false⟩  -- 656566655 (hub 9, ring 14)
def hW28 : Config := ⟨false, [0], MW.mwProg [false, true, true, false, true, true, false] false⟩  -- 656656655 (hub 9, ring 14)
def hW29 : Config := ⟨false, [0], MW.mwProg [false, true, true, true, false, true, false] false⟩  -- 656665655 (hub 9, ring 14)
def hW30 : Config := ⟨false, [0], MW.mwProg [true, false, true, false, true, true, false] false⟩  -- 665656655 (hub 9, ring 14)
def hW31 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, false, true, true] false⟩  -- 656565665 (hub 9, ring 14)
def hW32 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, false, false, false, false] false⟩  -- 6565655555 (hub 10, ring 13)
def hW33 : Config := ⟨false, [0], MW.mwProg [false, true, true, true, false, false, false, false] false⟩  -- 6566655555 (hub 10, ring 14)
def hW34 : Config := ⟨false, [0], MW.mwProg [true, false, true, true, false, false, false, false] false⟩  -- 6656655555 (hub 10, ring 14)
def hW35 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, true, false, false, false] false⟩  -- 6565665555 (hub 10, ring 14)
def hW36 : Config := ⟨false, [0], MW.mwProg [false, true, true, false, true, false, false, false] false⟩  -- 6566565555 (hub 10, ring 14)
def hW37 : Config := ⟨false, [0], MW.mwProg [false, false, false, true, false, true, false, false] false⟩  -- 6555656555 (hub 10, ring 13)
def hW38 : Config := ⟨false, [0], MW.mwProg [false, false, false, true, true, true, false, false] false⟩  -- 6555666555 (hub 10, ring 14)
def hW39 : Config := ⟨false, [0], MW.mwProg [false, false, true, false, true, true, false, false] false⟩  -- 6556566555 (hub 10, ring 14)
def hW40 : Config := ⟨false, [0], MW.mwProg [false, false, true, true, false, true, false, false] false⟩  -- 6556656555 (hub 10, ring 14)
def hW41 : Config := ⟨false, [0], MW.mwProg [false, true, false, false, true, true, false, false] false⟩  -- 6565566555 (hub 10, ring 14)
def hW42 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, false, true, false, false] false⟩  -- 6565656555 (hub 10, ring 14)
def hW43 : Config := ⟨false, [0], MW.mwProg [true, false, false, false, true, true, false, false] false⟩  -- 6655566555 (hub 10, ring 14)
def hW44 : Config := ⟨false, [0], MW.mwProg [false, false, true, false, true, false, true, false] false⟩  -- 6556565655 (hub 10, ring 14)
def hW45 : Config := ⟨false, [0], MW.mwProg [false, true, false, false, true, false, true, false] false⟩  -- 6565565655 (hub 10, ring 14)
def hW46 : Config := ⟨false, [0], MW.mwProg [false, true, true, false, false, false, false, false, false] false⟩  -- 65665555555 (hub 11, ring 14)
def hW47 : Config := ⟨false, [0], MW.mwProg [false, true, false, true, false, false, false, false, false] false⟩  -- 65656555555 (hub 11, ring 14)
def hW48 : Config := ⟨false, [0], MW.mwProg [false, false, false, true, true, false, false, false, false] false⟩  -- 65556655555 (hub 11, ring 14)
def hW49 : Config := ⟨false, [0], MW.mwProg [false, false, true, false, true, false, false, false, false] false⟩  -- 65565655555 (hub 11, ring 14)
def hW50 : Config := ⟨false, [0], MW.mwProg [false, false, false, true, false, true, false, false, false] false⟩  -- 65556565555 (hub 11, ring 14)
def hW51 : Config := ⟨false, [0], MW.mwProg [false, false, false, true, false, false, true, false, false] false⟩  -- 65556556555 (hub 11, ring 14)

/-- Control: the hub-6 all-hexagon wheel 6:6^6 (ring 12) is not D-reducible; the kernel must reject its certificate. -/
def hX : Config := ⟨false, [0], MW.mwProg [true, true, true, true] true⟩

end FourColor.Ring14
