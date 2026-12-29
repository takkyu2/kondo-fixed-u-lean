module

public import Kondo.LadderCollision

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

def priceAt (ψ : M → M → ℝ) (q s : ℝ) (m : List M) :=
  ticket (q*s) m * (1 + collision ψ m / s)

@[simp] theorem price_nil (ψ : M → M → ℝ) (q s : ℝ) : priceAt ψ q s [] = 1 := by
  simp [priceAt,ticket,collision]

theorem ChargeMap.bare (h : ChargeMap ψ) (hq : 0 < q) (hs : 0 < s) (m : List M) :
    ticket (q*s) m ≤ priceAt ψ q s m := by
  exact le_mul_of_one_le_right (pow_nonneg (mul_pos hq hs).le _)
    (le_add_of_nonneg_right (div_nonneg (h.pos _) hs.le))

theorem ChargeMap.fee (h : ChargeMap ψ) (hq : 0 < q) (hs : 0 < s) (m : List M) :
    0 ≤ priceAt ψ q s m := (pow_nonneg (mul_pos hq hs).le _).trans (h.bare hq hs m)

theorem price_lo (h : ChargeMap ψ) (hq : 0 < q) (hl : 0 < l) (hs : l ≤ s) :
    ∀ m : List M, m ≠ [] → priceAt ψ q l m ≤ (l/s)*priceAt ψ q s m := by
  intro m hm
  have hs' := hl.trans_le hs
  have hr : l/s ≤ 1 := (div_le_one hs').mpr hs
  have hn : 1 ≤ m.length := List.length_pos_of_ne_nil hm
  have h₁ := pow_le_pow_of_le_one (div_pos hl hs').le hr hn
  rw [pow_one] at h₁
  have h₂ : (l/s)^m.length * collision ψ m ≤ (l/s)^2 * collision ψ m := by
    by_cases hk : 2 ≤ m.length
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (div_pos hl hs').le hr hk)
        (h.pos m)
    rw [collision_short (by omega),mul_zero,mul_zero]
  rw [priceAt,priceAt,ticket,ticket,show q*l = (l/s)*(q*s) by field_simp,mul_pow]
  have he : (l/s)^m.length * (1 + collision ψ m/l) ≤
      (l/s)*(1+collision ψ m/s) := by
    rw [mul_add,mul_one,mul_add,mul_one,← mul_div_assoc,
      show l/s*(collision ψ m/s) = (l/s)^2*collision ψ m/l by field_simp]
    exact add_le_add h₁ (div_le_div_of_nonneg_right h₂ hl.le)
  rw [mul_comm _ ((q*s)^_),mul_assoc,mul_left_comm (l/s)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem price_mono (h : ChargeMap ψ) (hq : 0 < q) (hl : 0 < l) (hs : l ≤ s) (m : List M) :
    priceAt ψ q l m ≤ priceAt ψ q s m := by
  by_cases hm : m = []
  · simp [hm]
  have ht := hl.trans_le hs
  exact (price_lo h hq hl hs _ hm).trans (mul_le_of_le_one_left (h.fee hq ht _)
    ((div_le_one ht).mpr hs))

end Reduction

end Kondo
