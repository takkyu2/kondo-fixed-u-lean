module

public import Kondo.ElimPermit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Noise

variable {I M L : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b h k p q r s t u v w z : ℝ} {A B W : List I} {m : List M} {i x y : I}
variable {C U : I → I → ℝ} {J : I → Poly I M} {G : Input I M}
  {v₀ : Poly I M} {L₀ : Key I M}

variable [Fintype I]

theorem Permit.layer (h : Permit C U J d b r p q) (ht : 0 ≤ t)
    (hf : ∀ i j, f j ≤ f i + d i j)
    (hi : ∀ u, Meter C b r (density q p f t u) (G u)) (u : Key I M) (i : I) :
    Meter C b r (fun A => r/4 * density q p f t u (i::A)) (layerTest (J i) G u) := by
  unfold layerTest
  apply (meter_sum (J i).support (fun k _ => ((hi (markKey k u)).prefix k.2).smul
    (J i k))).mono h.hn h.hr.le
  intro A
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.source i) (h.density_nn ht f u (i::A)))
  rw [budgetF,Finsupp.sum,Finset.sum_mul]
  apply sum_le_sum
  intro k _
  rw [density,cost_mark,density,legCost,unitCost]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (allow_mark ht (hf i) u.2 k.2 A)
      (mul_nonneg (pow_nonneg h.hq.le k.1.length) (unitCost_pos h.hq h.hp u).le))
    (pow_nonneg h.hb.le k.2.length)) (abs_nonneg (J i k)))
  exact le_of_eq (by unfold unitCost;ring)

end Reduction

end Kondo
