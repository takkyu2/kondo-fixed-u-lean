module

public import Kondo.EstuaryFreq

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

theorem project_row (E : Levels (oneBody J)) (B : Matrix V V ℂ) (x i : V) :
    (∑ k, (B *ᵥ columnC E.U k) x * columnC E.U k i) = B x i := by
  simp only [mulVec,dotProduct,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,columnC_unit (to_free E)]
  simp [mul_ite]

theorem free_modes (E : Levels (oneBody J)) (hj : ∀ i j, J i j = J j i)
    (hs : 0 < s) (x i : V) :
    freeR J s x i = ∑ k, (overlap E x i k:ℂ) * (poleDen s (E.e k))⁻¹ := by
  rw [← project_row E (freeR J s) x i]
  refine sum_congr rfl fun k _ => ?_
  rw [column_inverse E hj hs k,Pi.smul_apply,smul_eq_mul,overlap,Complex.ofReal_mul]
  unfold columnC
  ring

end Chrono

end Reduction

end Kondo
