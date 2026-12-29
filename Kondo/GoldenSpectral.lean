module

public import Kondo.GoldenLog

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Golden

open Info

variable {I : Type} [Fintype I] [DecidableEq I]
  {U R : Matrix I I ℝ} {p q c P Q : I → ℝ} {t : ℝ}
  {V : Type} [Fintype V] {A B : Op V} {T : ℝ}

theorem drop (hu : U * Uᵀ = 1) (hr : R * Rᵀ = 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (v : I → ℝ)
    (he : ∀ i j, (Real.log (p i) - Real.log (q j))*(Uᵀ * R) i j =
      jointMat U R v i j) :
    (∑ x, gram U p x x) ≤ ∑ x, gram R q x x * Real.exp (v x) := by
  have hh := logs hu hr hp hq (c := fun x => Real.exp (-v x)) (fun _ => Real.exp_pos _)
  have hk (i j : I) :
      p i * ((Uᵀ*R) i j)^2 * (Real.log (p i) - Real.log (q j)) =
        2*(p i*(Uᵀ * R) i j) * jointMat U R v i j / 2 := by
    rw [← he]
    ring
  have hm (x : I) : (gram U p x x * Real.exp (-v x) - gram R q x x)/Real.exp (-v x) =
      gram U p x x - gram R q x x * Real.exp (v x) := by
    rw [sub_div,mul_div_cancel_right₀ _ (Real.exp_pos _).ne',Real.exp_neg,div_inv_eq_mul]
  dsimp only at hh
  simp only [hk,← Finset.sum_div,linear hr,Real.log_exp,hm,mul_neg,sum_sub_distrib,
    sum_neg_distrib] at hh
  simp only [mul_assoc,← Finset.mul_sum _ _ (2:ℝ)] at hh
  linarith only [hh]

theorem diagonal_shift (hu : Uᵀ * U = 1) (hr : Rᵀ * R = 1)
    {d e v : I → ℝ} (hd : gram U d - gram R e = diagonal v) (i j : I) :
    (d i-e j)*(Uᵀ * R) i j = jointMat U R v i j := by
  have h : jointMat U R v = diagonal d * (Uᵀ * R) - Uᵀ * R * diagonal e := by
    rw [jointMat,← hd,Info.gram,Info.gram,mul_sub,sub_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U,hu,one_mul,hr,mul_one]
  rw [h,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

end Golden

end Kondo
