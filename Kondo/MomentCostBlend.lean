module

public import Kondo.MomentCostField
public import Kondo.MomentCostExchange

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace MomentCost

open Gas Readout Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Z : Op V} {g v u T h s : ℝ} {m : ℕ}

open Thermo

theorem balance (o : V → ℕ) (J : V → V → ℝ) (u : ℝ) (f : V → ℝ)
    (he : (s-h)*v = s*g) :
    let A := H o J g u - h • M f
    (s-h) • (H o J v u - A) + h • (H o J 0 u - s • M f - A) = 0 := by
  dsimp only
  rw [sub_sub_eq_add_sub,add_sub_right_comm,show H o J 0 u - s • M f - (H o J g u - h • M f) =
    H o J 0 u - H o J g u + (h-s) • M f by module,difference,difference]
  have hx := congrArg (fun t : ℝ => t • coupling V) he
  linear_combination (norm := module) (1:ℝ) • hx

theorem blend (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (u : ℝ) (f : V → ℝ)
    (ht : 0 < T) (hh : 0 < h) (hs : h < s) (he : (s-h)*v = s*g) :
    (s-h)*free (H o J v u) T + h*free (H o J 0 u - s • M f) T ≤
      s * free (H o J g u - h • M f) T := by
  have ha (x y : ℝ) : (H o J x u - y • M f)ᵀ = H o J x u - y • M f := by
    rw [transpose_sub,H_trans _ _ _ _ hj,transpose_smul,M_trans]
  have hx := mul_le_mul_of_nonneg_left (tangent (ha g h) (H_trans o J v u hj) ht)
    (sub_nonneg.mpr hs.le)
  have hy := mul_le_mul_of_nonneg_left (tangent (ha g h) (ha 0 s) ht) hh.le
  have hz := congrArg (gibbs (H o J g u - h • M f) T false) (balance o J u f he)
  simp only [map_add,map_smul,map_zero,smul_eq_mul] at hz
  linarith only [hx,hy,hz]

end MomentCost

end Kondo
