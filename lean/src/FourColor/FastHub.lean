import FourColor.HubCap

/-!
# A faster hubcap checker: parts packed into natural numbers

Each subpart of a part becomes six base-32 digits: spoke, hat, three fans (each
the bit set of the arities `5, 6, 7, 8, 9+` its range allows) and a kind digit.
A part of `n` subparts is the number with these `6 n` digits, so comparing,
meeting and rotating parts become a handful of bit operations that the kernel
runs on GMP numbers, instead of walking the part subpart by subpart.
-/

set_option autoImplicit false

namespace FourColor

namespace PRange

/-- The set of arities `5, 6, 7, 8, 9+` of a range, as five bits. -/
def msk : PRange → ℕ
  | pr55 => 1 | pr66 => 2 | pr77 => 4 | pr88 => 8 | pr99 => 16
  | pr56 => 3 | pr67 => 6 | pr78 => 12 | pr89 => 24
  | pr57 => 7 | pr68 => 14 | pr79 => 28
  | pr58 => 15 | pr69 => 30
  | pr59 => 31

end PRange

namespace FastHub

/-- Little-endian base-32 number of a digit list. -/
def code : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 32 * code ds

/-- The six digits of one subpart; `kc` is the kind digit of a `cons` subpart
(`2` for parts and the meet form of rules, `3` for the comparison form of rules). -/
def digS (kc : ℕ) : Part → List ℕ
  | .nil => []
  | .cons s h _ => [s.msk, h.msk, PRange.pr59.msk, PRange.pr59.msk, PRange.pr59.msk, kc]
  | .cons6 h f1 _ => [PRange.pr66.msk, h.msk, f1.msk, PRange.pr59.msk, PRange.pr59.msk, 1]
  | .cons7 h f1 f2 _ => [PRange.pr77.msk, h.msk, f1.msk, f2.msk, PRange.pr59.msk, 1]
  | .cons8 h f1 f2 f3 _ => [PRange.pr88.msk, h.msk, f1.msk, f2.msk, f3.msk, 1]

/-- The digits of a part padded to `n` subparts with free subparts of kind
digit `kp`. -/
def digP (kc kp : ℕ) : ℕ → Part → List ℕ
  | 0, _ => []
  | n + 1, .nil => [PRange.pr59.msk, PRange.pr59.msk, PRange.pr59.msk, PRange.pr59.msk, PRange.pr59.msk, kp] ++
      digP kc kp n .nil
  | n + 1, p@(.cons _ _ q) => digS kc p ++ digP kc kp n q
  | n + 1, p@(.cons6 _ _ q) => digS kc p ++ digP kc kp n q
  | n + 1, p@(.cons7 _ _ _ q) => digS kc p ++ digP kc kp n q
  | n + 1, p@(.cons8 _ _ _ _ q) => digS kc p ++ digP kc kp n q

/-- Code of a part (exactly `n` subparts). -/
def codeQ (n : ℕ) (p : Part) : ℕ := code (digP 2 2 n p)
/-- Comparison code of a rule (at most `n` subparts). -/
def codeC (n : ℕ) (r : Part) : ℕ := code (digP 3 3 n r)
/-- Meet code of a rule (at most `n` subparts). -/
def codeM (n : ℕ) (r : Part) : ℕ := code (digP 2 2 n r)

/-- Bit 0 of the five range digits of every subpart. -/
def lowW (n : ℕ) : ℕ := code ((List.replicate n [1, 1, 1, 1, 1, 0]).flatten)
/-- Bit 0 of the kind digit of every subpart. -/
def kindW (n : ℕ) : ℕ := code ((List.replicate n [0, 0, 0, 0, 0, 1]).flatten)
/-- All other bits of the `6 n` digits. -/
def restW (n : ℕ) : ℕ := code ((List.replicate n [31, 31, 31, 31, 31, 30]).flatten)

/-- Set comparison of packed parts: `lw = lowW n`. -/
def cmpB (lw a c : ℕ) : PartRel :=
  let m := Nat.land a c
  let z := Nat.lor (Nat.lor (Nat.lor (Nat.lor m (Nat.shiftRight m 1)) (Nat.shiftRight m 2))
    (Nat.shiftRight m 3)) (Nat.shiftRight m 4)
  cond (Nat.beq (Nat.land z lw) lw) (cond (Nat.beq m a) .subset .straddle) .disjoint

/-- Meet of packed parts: `kw = kindW n`, `rw = restW n`. -/
def meetB (kw rw a c : ℕ) : ℕ := Nat.lor (Nat.land (Nat.land a c) rw) (Nat.land (Nat.lor a c) kw)

/-- Rotation of a packed part of `n` subparts by `i` subparts. -/
def rotB (n i a : ℕ) : ℕ :=
  Nat.lor (Nat.shiftRight a (30 * i)) (Nat.shiftLeft (a % Nat.shiftLeft 1 (30 * i)) (30 * (n - i)))

end FastHub
end FourColor
