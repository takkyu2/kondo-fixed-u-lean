module

public import Kondo.FluctGain

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

variable {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {a g u h s : ℝ}
open Readout

theorem linear_bound {ω : Op V →ₗ[ℝ] ℝ} (hw : State ω)
    (hp : ∀ i, η i*η i = 1) (ha : 0 ≤ a) :
    let D := linear η a (Fintype.card V:ℝ)⁻¹
    ω (D*D) ≤ (a+1/2)^2 := by
  let n := (Fintype.card V:ℝ)
  let d := fun x => a+n⁻¹*value η x
  have he : linear η a n⁻¹ = diagonal d := by
    rw [linear,diag_M]
    ext i j
    by_cases h : i=j <;> simp [h,d]
  change ω (linear η a n⁻¹ * linear η a n⁻¹) ≤ _
  rw [he,diagonal_mul_diagonal]
  refine (diag_le hw (t:=fun _ => (a+1/2)^2) ?_).trans_eq (diag_const hw _)
  intro x
  have hh : |n⁻¹*value η x| ≤ 1/2 := by
    rcases (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)).eq_or_lt with hz|hn
    · simp [n,← hz]
    rw [← div_eq_inv_mul,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    exact (value_bound hp x).trans_eq (by ring)
  have hd : |d x| ≤ a+1/2 :=
    (abs_add_le _ _).trans (add_le_add (abs_of_nonneg ha).le hh)
  rw [← sq,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hd _

end Fluct

end Kondo
