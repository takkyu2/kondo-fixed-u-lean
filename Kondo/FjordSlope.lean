module

public import Kondo.FixedMixed
public import Kondo.RepBulk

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

variable {V : Type} [Fintype V] {A : Op V} {K : V → V → ℝ} {η : V → ℝ}
  {T v g : ℝ}

theorem price_slope (ha : Aᵀ = A) (hs : total V plus * A = A * total V plus)
    (ht : 0 < T) (h : ∀ i, let ω := gibbs A T false
      |crossed ω i i + v*leadingAt K η ω i| ≤ 4/10^18*g) :
    let ω := gibbs A T false
    |ω (total V exchange) - 2*v*ω (rkky K η)| ≤ 3*((Fintype.card V:ℝ)*(4/10^18*g)) := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  dsimp only at h ⊢
  rw [L.grand_eq ht] at h ⊢
  rw [total,map_sum,L.rkky_mean T hs,Finset.mul_sum,← sum_sub_distrib]
  have hh (i : V) : |L.equilibrium T (atSite i exchange) -
      2*v*(-(3/2)*leadingAt K η (L.equilibrium T) i)| ≤ 3*(4/10^18*g) := by
    rw [L.local_isotropic T hs]
    have hv := abs_le.mp (h i)
    rw [abs_le]
    constructor <;> linarith only [hv.1,hv.2]
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => hh i))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul];ring

end Chrono

end Reduction

end Kondo
