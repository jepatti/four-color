module

public import FCT.Bulk.Core

@[expose] public section

namespace FCT.Bulk
/-- Boolean check that every stage mask of a network is disjoint from its shift. -/
def netWFb : List (Nat × Nat) → Bool
  | [] => true
  | p :: t => Nat.beq (Nat.land p.2 (p.2 <<< p.1)) 0 && netWFb t
end FCT.Bulk
