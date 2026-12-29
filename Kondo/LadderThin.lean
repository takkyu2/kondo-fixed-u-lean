module

public import Kondo.LadderDelta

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

theorem marked_price (h : ChargeMap ψ) (hq : 0 < q) (hl : 0 < l) (hs : 2*l ≤ s)
    (hu : s ≤ 1) (m : List M) (hm : m ≠ []) :
    priceAt ψ q l m ≤ (3*l/s^2)*ticket (q*s) m := by
  have hs' : 0 < s := by linarith
  have hr : 2*(l/s) ≤ 1 := by rw [← mul_div_assoc,div_le_one hs']; exact hs
  have hp : (l/s)^m.length ≤ l/s := by
    simpa using pow_le_pow_of_le_one (div_pos hl hs').le
      (show l/s ≤ 1 by linarith) (List.length_pos_of_ne_nil hm)
  have he : (l/s)^m.length * collision ψ m ≤ 2*(l/s)^2 := by
    by_cases h₂ : 2 ≤ m.length
    · refine (mul_le_mul_of_nonneg_left (h.cap m) (by positivity)).trans ?_
      rw [mul_comm]
      simpa using attenuate (div_pos hl hs') hr h₂ (by decide)
    rw [collision_short (by omega),mul_zero]
    positivity
  rw [priceAt,ticket,ticket,show q*l = l/s*(q*s) by field_simp,mul_pow,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_add,mul_one,← mul_div_assoc]
  refine (add_le_add hp (div_le_div_of_nonneg_right he hl.le)).trans ?_
  field_simp
  linarith only [hu]

end Reduction

end Kondo
