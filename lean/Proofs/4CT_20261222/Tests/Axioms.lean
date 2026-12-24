import FCT.Main
/-! Run by hand: `lake env lean Tests/Axioms.lean`. Every line must name `propext`, `Classical.choice` and `Quot.sound` only. -/
#print axioms FCT.P633.fourColor
#print axioms FCT.P633.fourColor_graph
#print axioms FCT.P633.fourColor_plane
#print axioms FCT.P600.fourColor
#print axioms FCT.P600.fourColor_graph
#print axioms FCT.P600.fourColor_plane
#print axioms FCT.P542.fourColor
#print axioms FCT.P542.fourColor_graph
#print axioms FCT.P542.fourColor_plane
#print axioms FCT.P542.fourColor_native
#print axioms FCT.P542.fourColor_native_graph
#print axioms FCT.P542.fourColor_native_plane
#eval (FCT.P633.cfgs.length, FCT.P600.cfgs.length, FCT.P542.cfgs.length, FCT.P542.share.length)
