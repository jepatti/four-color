import FourColor.Lean632.P500HybD

/-!
# Configuration 1: chord settling, part 1

-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace P500Hyb

open FourColor.Masks

/-- Settling checks for chords (0, 1) to (0, 1). -/
theorem hok_0 : [(0, 1)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 3) to (0, 3). -/
theorem hok_3 : [(0, 3)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 4) to (0, 4). -/
theorem hok_6 : [(0, 4)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 4) to (3, 4). -/
theorem hok_9 : [(3, 4)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 5) to (2, 5). -/
theorem hok_12 : [(2, 5)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 6) to (0, 6). -/
theorem hok_15 : [(0, 6)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 6) to (3, 6). -/
theorem hok_18 : [(3, 6)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 7) to (0, 7). -/
theorem hok_21 : [(0, 7)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 7) to (3, 7). -/
theorem hok_24 : [(3, 7)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (6, 7) to (6, 7). -/
theorem hok_27 : [(6, 7)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 8) to (2, 8). -/
theorem hok_30 : [(2, 8)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (5, 8) to (5, 8). -/
theorem hok_33 : [(5, 8)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 9) to (0, 9). -/
theorem hok_36 : [(0, 9)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 9) to (3, 9). -/
theorem hok_39 : [(3, 9)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (6, 9) to (6, 9). -/
theorem hok_42 : [(6, 9)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 10) to (0, 10). -/
theorem hok_45 : [(0, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 10) to (3, 10). -/
theorem hok_48 : [(3, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (6, 10) to (6, 10). -/
theorem hok_51 : [(6, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (9, 10) to (9, 10). -/
theorem hok_54 : [(9, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 11) to (2, 11). -/
theorem hok_57 : [(2, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (5, 11) to (5, 11). -/
theorem hok_60 : [(5, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (8, 11) to (8, 11). -/
theorem hok_63 : [(8, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 12) to (0, 12). -/
theorem hok_66 : [(0, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 12) to (3, 12). -/
theorem hok_69 : [(3, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (6, 12) to (6, 12). -/
theorem hok_72 : [(6, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (9, 12) to (9, 12). -/
theorem hok_75 : [(9, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (0, 13) to (0, 13). -/
theorem hok_78 : [(0, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (3, 13) to (3, 13). -/
theorem hok_81 : [(3, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (6, 13) to (6, 13). -/
theorem hok_84 : [(6, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (9, 13) to (9, 13). -/
theorem hok_87 : [(9, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (12, 13) to (12, 13). -/
theorem hok_90 : [(12, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

end P500Hyb
end Bulk
end FourColor
