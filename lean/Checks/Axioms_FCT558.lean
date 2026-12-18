import FourColor.Complete
import FourColor.Conditional558
#print axioms FourColor.fourColorTheorem
#print axioms FourColor.fourColorTheorem_558_of_certs
-- expected: [propext, Classical.choice, Quot.sound]
#eval FourColor.keptConfigs.length  -- expected: 558
