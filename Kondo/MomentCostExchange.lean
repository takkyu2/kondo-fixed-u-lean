module

public import Kondo.MomentCostZero
public import Kondo.FixedMixed
public import Kondo.RepMixed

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

theorem zero_slope (o : V → ℕ) (hj : ∀ i j, J i j = J j i)
    (g u : ℝ) (ht : 0 < T) : free (H o J g u) T ≤ free (H o J 0 u) T := by
  have hh := tangent (H_trans o J 0 u hj) (H_trans o J g u hj) ht
  rw [difference,map_smul,zero_exchange,smul_zero,add_zero] at hh
  exact hh

set_option exponentiation.threshold 1024

theorem diagonal (hv : 0 < v) (hl : v ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T)
    (hc : v ≤ 1/2^250 ∨ T ≤ v/40) (m : ℕ) (i : Cube m) :
    |crossed (gibbs (H (ordering _) (cubeJ m) v u) T false) i i| ≤ 0.094*v := by
  by_cases hh : v ≤ 1/2^250
  · exact (cube_fixed_u_mixed m _ (ordering_injective _) v u T hv hh hu hu' ht).1 i i
  have hr := Rep.cube m hv hl hu (show u ≤ v/8 by linarith only [hu',hh])
  exact (hr.mixed (ordering_injective _) cube_symm (cube_bip m) ht (hc.resolve_left hh)).1.diag i i

theorem exchange_cost (hv : 0 < v) (hl : v ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T)
    (hc : v ≤ 1/2^250 ∨ T ≤ v/40) (m : ℕ) :
    -(0.282*v)*(Fintype.card (Cube m):ℝ) ≤
      gibbs (H (ordering _) (cubeJ m) v u) T false (coupling _) := by
  rw [coupling,map_sum,mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  rw [(thermal_rotation _ _ _ _ _ _).local_energy]
  linarith only [(abs_le.mp (diagonal hv hl hu hu' ht hc m i)).1]

end MomentCost

end Kondo
