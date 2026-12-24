module

public import FCT.Conf

@[expose] public section

/-!
# A single face of size `s` with its `s` nodes, as a kernel map

Node `i` has darts `3i` (on the face), `3i+1` (on ring face `i-1`), `3i+2` (cut dart, ring face `i`).
Ring faces `0..s-1`, the kernel face is `s`. Used for `s = 2, 3, 4` (digon, triangle, square).
-/

namespace FCT.Configs

open FCT.Dred

def faceConf (s : ℕ) : Conf where
  m := 3 * s
  nL := (List.range (3 * s)).map fun j => if j % 3 = 2 then j - 2 else j + 1
  niL := (List.range (3 * s)).map fun j => if j % 3 = 0 then j + 2 else j - 1
  eL := (List.range (3 * s)).map fun j =>
    if j % 3 = 0 then 3 * ((j / 3 + 1) % s) + 1
    else if j % 3 = 1 then 3 * ((j / 3 + s - 1) % s) else j
  faceL := (List.range (3 * s)).map fun j =>
    if j % 3 = 0 then s else if j % 3 = 1 then (j / 3 + s - 1) % s else j / 3
  ringL := (List.range s).map fun i => 3 * i + 2
  nF := s + 1

theorem face2_valid : (faceConf 2).valid = true := by decide +kernel
theorem face3_valid : (faceConf 3).valid = true := by decide +kernel
theorem face4_valid : (faceConf 4).valid = true := by decide +kernel

end FCT.Configs
