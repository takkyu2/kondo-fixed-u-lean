module

public import Kondo.MomentCostBasic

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

def coupling (V : Type) [Fintype V] := ∑ i : V, atSite i exchange

theorem difference (o : V → ℕ) (J : V → V → ℝ) (g v u : ℝ) :
    H o J g u - H o J v u = (g-v) • coupling V := by
  simp only [H,coupling,lift_add,lift_smul,sum_add_distrib,← Finset.smul_sum]
  module

theorem zero_exchange (o : V → ℕ) (J : V → V → ℝ) (u T : ℝ) (c : Bool) :
    gibbs (H o J 0 u) T c (coupling V) = 0 := by
  rw [coupling,map_sum]
  apply sum_eq_zero
  intro i _
  have hq : Commute (atSite i px) (totalQ V) := by
    apply Commute.sum_right
    exact fun j _ => count i j
  let Z := atSite i elZ * atSite i locZ
  have h : Z * atSite i px = -(atSite i px * Z) := by
    dsimp [Z]
    rw [← mul_assoc (atSite i px),electron,mul_assoc _ (atSite i px),local_flip,mul_neg,neg_neg,mul_assoc]
  have h0 := thermal_central T c (invariant o J u i).eq hq.symm.eq (atSite i px * Z)
  rw [comm,mul_assoc _ Z,h,mul_neg,← mul_assoc,← mul_assoc,square,one_mul,map_sub,map_neg] at h0
  rw [(thermal_rotation o J 0 u T c).local_energy,crossed]
  linarith

end MomentCost

end Kondo
