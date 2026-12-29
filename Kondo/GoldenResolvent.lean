module

public import Kondo.GoldenLine
public import Kondo.GoldenWeights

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

theorem test (hu : U * Uᵀ = 1) (hr : R * Rᵀ = 1) (p q d : I → ℝ) (t : ℝ) :
    (∑ i, ∑ j, line (p i) (q j) t * (jointMat U R d i j)^2) =
      ∑ x, line (gram U p x x) (gram R q x x) t * d x^2 := by
  simp only [line_eq,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum _ _ (1-t),← Finset.mul_sum _ _ t]
  rw [row hr,Info.weighted hu]

theorem upper {a : ℝ} (ha : 0 < a) (b y : ℝ) :
    2*b*y - a*y^2 ≤ b^2/a := by
  rw [le_div_iff₀ ha]
  linarith only [sq_nonneg (b-a*y)]

theorem bound (hu : U * Uᵀ = 1) (hr : R * Rᵀ = 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (d : I → ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∑ x, (2*gram U p x x*d x - line (gram U p x x) (gram R q x x) t*d x^2)) ≤
      ∑ i, ∑ j, p i * ((Uᵀ * R) i j)^2 * p i / line (p i) (q j) t := by
  rw [sum_sub_distrib,← linear hr,← test hu hr]
  simp only [← sum_sub_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  exact (upper (line_pos (hp i) (hq j) ht) (p i*(Uᵀ * R) i j)
    (jointMat U R d i j)).trans_eq (by ring)

end Golden

end Kondo
