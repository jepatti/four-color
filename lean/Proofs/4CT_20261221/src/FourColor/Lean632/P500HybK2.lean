import FourColor.Lean632.P500HybD

/-!
# Configuration 1: chord settling, part 2

-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace P500Hyb

open FourColor.Masks

/-- Settling checks for chords (0, 2) to (0, 2). -/
theorem hok_1 : [(0, 2)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 3) to (1, 3). -/
theorem hok_4 : [(1, 3)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 4) to (1, 4). -/
theorem hok_7 : [(1, 4)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 5) to (0, 5). -/
theorem hok_10 : [(0, 5)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 5) to (3, 5). -/
theorem hok_13 : [(3, 5)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 6) to (1, 6). -/
theorem hok_16 : [(1, 6)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (4, 6) to (4, 6). -/
theorem hok_19 : [(4, 6)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 7) to (1, 7). -/
theorem hok_22 : [(1, 7)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (4, 7) to (4, 7). -/
theorem hok_25 : [(4, 7)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 8) to (0, 8). -/
theorem hok_28 : [(0, 8)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 8) to (3, 8). -/
theorem hok_31 : [(3, 8)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (6, 8) to (6, 8). -/
theorem hok_34 : [(6, 8)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 9) to (1, 9). -/
theorem hok_37 : [(1, 9)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (4, 9) to (4, 9). -/
theorem hok_40 : [(4, 9)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (7, 9) to (7, 9). -/
theorem hok_43 : [(7, 9)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 10) to (1, 10). -/
theorem hok_46 : [(1, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (4, 10) to (4, 10). -/
theorem hok_49 : [(4, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (7, 10) to (7, 10). -/
theorem hok_52 : [(7, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 11) to (0, 11). -/
theorem hok_55 : [(0, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 11) to (3, 11). -/
theorem hok_58 : [(3, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (6, 11) to (6, 11). -/
theorem hok_61 : [(6, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (9, 11) to (9, 11). -/
theorem hok_64 : [(9, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 12) to (1, 12). -/
theorem hok_67 : [(1, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (4, 12) to (4, 12). -/
theorem hok_70 : [(4, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (7, 12) to (7, 12). -/
theorem hok_73 : [(7, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (10, 12) to (10, 12). -/
theorem hok_76 : [(10, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 13) to (1, 13). -/
theorem hok_79 : [(1, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (4, 13) to (4, 13). -/
theorem hok_82 : [(4, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (7, 13) to (7, 13). -/
theorem hok_85 : [(7, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (10, 13) to (10, 13). -/
theorem hok_88 : [(10, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

end P500Hyb
end Bulk
end FourColor
