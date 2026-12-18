import FourColor.Lean632.ZHybD

/-!
# Configuration 1: the levels and the witnesses

-/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor
namespace Bulk
namespace ZHyb

open FourColor.Masks

theorem hlev_0 : levelCheck ms dm R' wl EL 0 = true := by decide +kernel

theorem hlev_1 : levelCheck ms dm R' wl EL 1 = true := by decide +kernel

theorem hlev_2 : levelCheck ms dm R' wl EL 2 = true := by decide +kernel

theorem hlev_3 : levelCheck ms dm R' wl EL 3 = true := by decide +kernel

theorem hlev_4 : levelCheck ms dm R' wl EL 4 = true := by decide +kernel

theorem hlev_5 : levelCheck ms dm R' wl EL 5 = true := by decide +kernel

theorem hlev_6 : levelCheck ms dm R' wl EL 6 = true := by decide +kernel

theorem hlev_7 : levelCheck ms dm R' wl EL 7 = true := by decide +kernel

theorem hlev_8 : levelCheck ms dm R' wl EL 8 = true := by decide +kernel

theorem hlev_9 : levelCheck ms dm R' wl EL 9 = true := by decide +kernel

theorem hlev_10 : levelCheck ms dm R' wl EL 10 = true := by decide +kernel

theorem hlev_11 : levelCheck ms dm R' wl EL 11 = true := by decide +kernel

theorem hlev_12 : levelCheck ms dm R' wl EL 12 = true := by decide +kernel

theorem hlev_13 : levelCheck ms dm R' wl EL 13 = true := by decide +kernel

theorem hlev_14 : levelCheck ms dm R' wl EL 14 = true := by decide +kernel

theorem hlev_15 : levelCheck ms dm R' wl EL 15 = true := by decide +kernel

theorem hlev_16 : levelCheck ms dm R' wl EL 16 = true := by decide +kernel

theorem hlev_17 : levelCheck ms dm R' wl EL 17 = true := by decide +kernel

theorem hlev_18 : levelCheck ms dm R' wl EL 18 = true := by decide +kernel

theorem hlev_19 : levelCheck ms dm R' wl EL 19 = true := by decide +kernel

theorem hlev_20 : levelCheck ms dm R' wl EL 20 = true := by decide +kernel

theorem hlev_21 : levelCheck ms dm R' wl EL 21 = true := by decide +kernel

theorem hlev_22 : levelCheck ms dm R' wl EL 22 = true := by decide +kernel

theorem hlev_23 : levelCheck ms dm R' wl EL 23 = true := by decide +kernel

theorem hlev_24 : levelCheck ms dm R' wl EL 24 = true := by decide +kernel

theorem hlev_25 : levelCheck ms dm R' wl EL 25 = true := by decide +kernel

theorem hlev_26 : levelCheck ms dm R' wl EL 26 = true := by decide +kernel

theorem hlev_27 : levelCheck ms dm R' wl EL 27 = true := by decide +kernel

theorem hlev_28 : levelCheck ms dm R' wl EL 28 = true := by decide +kernel

theorem hlev_29 : levelCheck ms dm R' wl EL 29 = true := by decide +kernel

theorem hlev_30 : levelCheck ms dm R' wl EL 30 = true := by decide +kernel

theorem hlev_31 : levelCheck ms dm R' wl EL 31 = true := by decide +kernel

theorem hlev_32 : levelCheck ms dm R' wl EL 32 = true := by decide +kernel

theorem hlev : ∀ r, r < wl.length → levelCheck ms dm R' wl EL r = true := by
  intro r hr
  rw [show wl.length = 33 from rfl] at hr
  match r, hr with
  | 0, _ => exact hlev_0
  | 1, _ => exact hlev_1
  | 2, _ => exact hlev_2
  | 3, _ => exact hlev_3
  | 4, _ => exact hlev_4
  | 5, _ => exact hlev_5
  | 6, _ => exact hlev_6
  | 7, _ => exact hlev_7
  | 8, _ => exact hlev_8
  | 9, _ => exact hlev_9
  | 10, _ => exact hlev_10
  | 11, _ => exact hlev_11
  | 12, _ => exact hlev_12
  | 13, _ => exact hlev_13
  | 14, _ => exact hlev_14
  | 15, _ => exact hlev_15
  | 16, _ => exact hlev_16
  | 17, _ => exact hlev_17
  | 18, _ => exact hlev_18
  | 19, _ => exact hlev_19
  | 20, _ => exact hlev_20
  | 21, _ => exact hlev_21
  | 22, _ => exact hlev_22
  | 23, _ => exact hlev_23
  | 24, _ => exact hlev_24
  | 25, _ => exact hlev_25
  | 26, _ => exact hlev_26
  | 27, _ => exact hlev_27
  | 28, _ => exact hlev_28
  | 29, _ => exact hlev_29
  | 30, _ => exact hlev_30
  | 31, _ => exact hlev_31
  | 32, _ => exact hlev_32
  | r + 33, h => exact absurd h (by omega)

theorem hwit_0 : witCheckL ms dm P wlL EL 0 = true := by decide +kernel

theorem hwit_1 : witCheckL ms dm P wlL EL 1 = true := by decide +kernel

theorem hwit_2 : witCheckL ms dm P wlL EL 2 = true := by decide +kernel

theorem hwit_3 : witCheckL ms dm P wlL EL 3 = true := by decide +kernel

theorem hwit_4 : witCheckL ms dm P wlL EL 4 = true := by decide +kernel

theorem hwit_5 : witCheckL ms dm P wlL EL 5 = true := by decide +kernel

theorem hwit_6 : witCheckL ms dm P wlL EL 6 = true := by decide +kernel

theorem hwit_7 : witCheckL ms dm P wlL EL 7 = true := by decide +kernel

theorem hwit_8 : witCheckL ms dm P wlL EL 8 = true := by decide +kernel

theorem hwit_9 : witCheckL ms dm P wlL EL 9 = true := by decide +kernel

theorem hwit_10 : witCheckL ms dm P wlL EL 10 = true := by decide +kernel

theorem hwit_11 : witCheckL ms dm P wlL EL 11 = true := by decide +kernel

theorem hwit_12 : witCheckL ms dm P wlL EL 12 = true := by decide +kernel

theorem hwit_13 : witCheckL ms dm P wlL EL 13 = true := by decide +kernel

theorem hwit_14 : witCheckL ms dm P wlL EL 14 = true := by decide +kernel

theorem hwit_15 : witCheckL ms dm P wlL EL 15 = true := by decide +kernel

theorem hwit_16 : witCheckL ms dm P wlL EL 16 = true := by decide +kernel

theorem hwit_17 : witCheckL ms dm P wlL EL 17 = true := by decide +kernel

theorem hwit_18 : witCheckL ms dm P wlL EL 18 = true := by decide +kernel

theorem hwit_19 : witCheckL ms dm P wlL EL 19 = true := by decide +kernel

theorem hwit_20 : witCheckL ms dm P wlL EL 20 = true := by decide +kernel

theorem hwit_21 : witCheckL ms dm P wlL EL 21 = true := by decide +kernel

theorem hwit_22 : witCheckL ms dm P wlL EL 22 = true := by decide +kernel

theorem hwit_23 : witCheckL ms dm P wlL EL 23 = true := by decide +kernel

theorem hwit_24 : witCheckL ms dm P wlL EL 24 = true := by decide +kernel

theorem hwit_25 : witCheckL ms dm P wlL EL 25 = true := by decide +kernel

theorem hwit_26 : witCheckL ms dm P wlL EL 26 = true := by decide +kernel

theorem hwit_27 : witCheckL ms dm P wlL EL 27 = true := by decide +kernel

theorem hwit_28 : witCheckL ms dm P wlL EL 28 = true := by decide +kernel

theorem hwit_29 : witCheckL ms dm P wlL EL 29 = true := by decide +kernel

theorem hwit_30 : witCheckL ms dm P wlL EL 30 = true := by decide +kernel

theorem hwit_31 : witCheckL ms dm P wlL EL 31 = true := by decide +kernel

theorem hwit_32 : witCheckL ms dm P wlL EL 32 = true := by decide +kernel

theorem hwitB : ∀ r, r < wl.length → witCheckL ms dm P wlL EL r = true := by
  intro r hr
  rw [show wl.length = 33 from rfl] at hr
  match r, hr with
  | 0, _ => exact hwit_0
  | 1, _ => exact hwit_1
  | 2, _ => exact hwit_2
  | 3, _ => exact hwit_3
  | 4, _ => exact hwit_4
  | 5, _ => exact hwit_5
  | 6, _ => exact hwit_6
  | 7, _ => exact hwit_7
  | 8, _ => exact hwit_8
  | 9, _ => exact hwit_9
  | 10, _ => exact hwit_10
  | 11, _ => exact hwit_11
  | 12, _ => exact hwit_12
  | 13, _ => exact hwit_13
  | 14, _ => exact hwit_14
  | 15, _ => exact hwit_15
  | 16, _ => exact hwit_16
  | 17, _ => exact hwit_17
  | 18, _ => exact hwit_18
  | 19, _ => exact hwit_19
  | 20, _ => exact hwit_20
  | 21, _ => exact hwit_21
  | 22, _ => exact hwit_22
  | 23, _ => exact hwit_23
  | 24, _ => exact hwit_24
  | 25, _ => exact hwit_25
  | 26, _ => exact hwit_26
  | 27, _ => exact hwit_27
  | 28, _ => exact hwit_28
  | 29, _ => exact hwit_29
  | 30, _ => exact hwit_30
  | 31, _ => exact hwit_31
  | 32, _ => exact hwit_32
  | r + 33, h => exact absurd h (by omega)

end ZHyb
end Bulk
end FourColor
