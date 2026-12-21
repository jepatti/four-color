import FourColor.Genred.CtrCross
import FourColor.Genred.ChordG3
import FourColor.Genred.ChordG4

set_option autoImplicit false

/-! The `hchk` certificates of G3 and G4 (separating + merging flip): every contract ring trace of
the twice-flipped configuration `cff` (one contract edge, index 27 / 31) is in the Kempe
co-closure of the ring traces of `cf`.  Bulk certificates, no residual. -/

namespace FourColor

theorem G3_hchk {et : List Color}
    (htr : (cfmap Bulk.ChordG3.cff).map.CcRingTrace (cfcontract Bulk.ChordG3.cff)
      (cfmap Bulk.ChordG3.cff).cpring et) :
    KempeCoclosure ((cfmap Bulk.ChordG3.cf).map.RingTrace (cfmap Bulk.ChordG3.cf).cpring) et :=
  ctr_coclosure_known (by decide +kernel) Bulk.ChordG3.m Bulk.ChordG3.hcf _ Bulk.ChordG3.known
    (by rw [← chordCheck_eq]; exact Bulk.ChordG3.hchk) htr

theorem G4_hchk {et : List Color}
    (htr : (cfmap Bulk.ChordG4.cff).map.CcRingTrace (cfcontract Bulk.ChordG4.cff)
      (cfmap Bulk.ChordG4.cff).cpring et) :
    KempeCoclosure ((cfmap Bulk.ChordG4.cf).map.RingTrace (cfmap Bulk.ChordG4.cf).cpring) et :=
  ctr_coclosure_known (by decide +kernel) Bulk.ChordG4.m Bulk.ChordG4.hcf _ Bulk.ChordG4.known
    (by rw [← chordCheck_eq]; exact Bulk.ChordG4.hchk) htr

end FourColor
