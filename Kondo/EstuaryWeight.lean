module

public import Kondo.EstuaryBubble

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

open DOS
variable {η : V → ℝ}

theorem raw_leading (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (x : V) (S : V → ℝ) (hd : 0 < d) :
    2 * rawArea J x S d - rawArea J x S (2*d) = 2*(-Real.pi) * leading J η S d x := by
  simp only [rawArea,leading,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [bubble_tail hj hp hd,bubble_tail hj hp (by positivity),freeK]
  simp only [Nat.cast_ofNat]
  field_simp
  ring

theorem cutoff_error {w y p q : ℝ} (hd : 0 < d)
    (h₁ : |2*(-Real.pi)*w - p| ≤ 2*d)
    (h₂ : |2*(-Real.pi)*w - q| ≤ 2*(2*d))
    (he : 2*p - q = 2*(-Real.pi)*y) :
    |w-y| ≤ 2*d := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*Real.pi)
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi),← abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,he,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le hd.le]

end Chrono

end Reduction

end Kondo
