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

theorem Permit.tail (h : Permit C U J d b r p q) (ht : 0 ≤ t)
    (hf : ∀ i j, f j ≤ f i + d i j)
    (hi : ∀ u, Meter C b r (density q p f t u) (G u)) (u : Key I M) (i : I) :
    Meter C b r (fun A => r/4 * density q p f t u (i::A)) (tailTest U G u i) := by
  unfold tailTest
  apply (meter_sum univ (fun j _ => (hi (tailKey j u)).smul
    ((-1:ℝ)^u.2.length * U i j))).mono h.hn h.hr.le
  intro A
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.linear i) (h.density_nn ht f u (i::A)))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,density,cost_tail,density]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (allow_tail ht (h.hd i j) (hf i j) u.2 A)
    (mul_nonneg h.hp.le (unitCost_pos h.hq h.hp u).le)) (abs_nonneg (U i j)))
  exact le_of_eq (by ring)

end Reduction

end Kondo
