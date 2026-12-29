module

public import Kondo.LadderFlowBudget

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable {ψ : M → M → ℝ} {l : ℝ}
variable [Fintype I]
variable {F : ℝ → Matrix I I ℝ} {δ : ℝ}

theorem half_descend (hs : 0 < s) (hl : l ≤ descend s) : 2*l ≤ s := by
  unfold descend at hl
  linarith only [hs,hl]

theorem room_step (hs : 0 < s) (hl : 0 < l) (hd : 0 < δ) :
    δ*l*Real.sqrt (Real.sqrt s)/64 + δ*l*reserve s l + δ*l*(2^13*(l/s)+Real.sqrt (Real.sqrt s)/32) ≤
      δ*l*reserve (descend s) l := by
  have he := fourth_descend hs
  rw [reserve,reserve,he,descend,show l / (s/2^16) = 2^16*(l/s) by ring]
  linarith only [show 0 < δ*l*Real.sqrt (Real.sqrt s) by positivity,show 0 < δ*l*(l/s) by positivity]

theorem room_small (hs : 0 < s) (hl : 0 < l) (hh : s ≤ 1) :
    Real.sqrt (Real.sqrt s)/64 ≤ reserve (descend s) l := by
  have he : Real.sqrt (Real.sqrt s) ≤ 1 := by simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hh)
  exact le_trans (by linarith : Real.sqrt (Real.sqrt s)/64 ≤ 1/2)
    (reserve_room (descend_pos hs) ((descend_le hs).trans hh) hl)

end Reduction

end Kondo
