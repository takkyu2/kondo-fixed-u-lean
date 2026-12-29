module

public import Kondo.BrookCost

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

theorem InverseRow.pass (he : InverseRow E) (x : V) (b : ℝ)
    (hp : Continuous p) (hf : ∀ e, Continuous (F e)) (hr : 0 ≤ r)
    (hl : ∀ e : ℝ, e ≠ 0 → (∫ t in (0:ℝ)..b, p t * F e t ^ 2) ≤ q + r * (e^2)⁻¹) :
    power b p (packet E x F) ≤ q + r*(5/3) := by
  rw [packet_power E x b hp hf]
  refine (sum_le_sum (s := univ) fun k _ => mul_le_mul_of_nonneg_right
    (hl _ (he.gap k)) (sq_nonneg (E.U x k))).trans ?_
  simp only [add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,row_unit,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (he.debt x) hr)

end Chrono

end Reduction

end Kondo
