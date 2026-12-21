import FourColor.Lean632.P500HybD

/-!
# Configuration 1: chord settling, part 3

-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace P500Hyb

open FourColor.Masks

/-- Settling checks for chords (1, 2) to (1, 2). -/
theorem hok_2 : [(1, 2)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 3) to (2, 3). -/
theorem hok_5 : [(2, 3)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 4) to (2, 4). -/
theorem hok_8 : [(2, 4)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 5) to (1, 5). -/
theorem hok_11 : [(1, 5)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (4, 5) to (4, 5). -/
theorem hok_14 : [(4, 5)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 6) to (2, 6). -/
theorem hok_17 : [(2, 6)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (5, 6) to (5, 6). -/
theorem hok_20 : [(5, 6)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 7) to (2, 7). -/
theorem hok_23 : [(2, 7)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (5, 7) to (5, 7). -/
theorem hok_26 : [(5, 7)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 8) to (1, 8). -/
theorem hok_29 : [(1, 8)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (4, 8) to (4, 8). -/
theorem hok_32 : [(4, 8)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (7, 8) to (7, 8). -/
theorem hok_35 : [(7, 8)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 9) to (2, 9). -/
theorem hok_38 : [(2, 9)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (5, 9) to (5, 9). -/
theorem hok_41 : [(5, 9)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (8, 9) to (8, 9). -/
theorem hok_44 : [(8, 9)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 10) to (2, 10). -/
theorem hok_47 : [(2, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (5, 10) to (5, 10). -/
theorem hok_50 : [(5, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (8, 10) to (8, 10). -/
theorem hok_53 : [(8, 10)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (1, 11) to (1, 11). -/
theorem hok_56 : [(1, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (4, 11) to (4, 11). -/
theorem hok_59 : [(4, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (7, 11) to (7, 11). -/
theorem hok_62 : [(7, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (10, 11) to (10, 11). -/
theorem hok_65 : [(10, 11)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 12) to (2, 12). -/
theorem hok_68 : [(2, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (5, 12) to (5, 12). -/
theorem hok_71 : [(5, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (8, 12) to (8, 12). -/
theorem hok_74 : [(8, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (11, 12) to (11, 12). -/
theorem hok_77 : [(11, 12)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (2, 13) to (2, 13). -/
theorem hok_80 : [(2, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (5, 13) to (5, 13). -/
theorem hok_83 : [(5, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (8, 13) to (8, 13). -/
theorem hok_86 : [(8, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

/-- Settling checks for chords (11, 13) to (11, 13). -/
theorem hok_89 : [(11, 13)].all
    (fun qp => okCheckT ms dm P P500Mask.certMask (P500Mask.okf qp.1 qp.2)
      (okBig dm qp.1 qp.2 R' H') (Sf qp.1 qp.2)) = true := by
  decide +kernel

end P500Hyb
end Bulk
end FourColor
