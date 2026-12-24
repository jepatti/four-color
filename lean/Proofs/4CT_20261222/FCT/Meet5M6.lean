module

public import FCT.Meet5

@[expose] public section

namespace FCT.M5

theorem meetB6 : ((List.range' 768 128).all fun m1 => !validB m1 ||
    (List.range 1024).all fun m2 => (m1 &&& m2 != 0) || !validB m2) = true := by decide +kernel

end FCT.M5
