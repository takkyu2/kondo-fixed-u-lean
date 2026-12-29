module

public import Kondo.BraggHigh

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

set_option exponentiation.threshold 1024

variable (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)

include hg hl hu hu'

theorem high_sum (hc : 2^59*g^2 ≤ T) (s : Finset (Cube m)) (j : Cube m) :
    |(∑ i ∈ s, column (state m g u T) j i) - s.card*mass (state m g u T)| ≤ 1024 := by
  have ht : 0 < T := (show 0 < 2^59*g^2 by positivity).trans_le hc
  have hx := high hg hl hu (hu'.trans (by norm_num)) hc j
  have hn : 0 ≤ mass (state m g u T) := (bounds (legal m g u ht)).1
  have hs : 0 ≤ (s.card:ℝ)*mass (state m g u T) := by positivity
  have hl' : (s.card:ℝ)*mass (state m g u T) ≤ 1024 := by
    simp only [abs_column hg hu ht,column_size] at hx
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast s.card_le_univ) hn).trans hx
  simp only [← abs_column hg hu ht]
  have ht' := (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => abs_nonneg (zz (state m g u T) j i))).trans hx
  have hp : 0 ≤ ∑ i ∈ s, |zz (state m g u T) j i| := sum_nonneg fun _ _ => abs_nonneg _
  exact abs_le.mpr ⟨by linarith only [hp,hl'],by linarith only [ht',hs]⟩

theorem Rows.all (θ : ℕ → ℝ) (ht : ∀ m, 0 < θ m) : Rows (fun m => state m g u (θ m)) := by
  intro ε he
  have hc : 3*g/4+u/2 ≤ 1 := by linarith only [hl,hu']
  obtain ⟨N,hN⟩ := column_free hg hu hc (show 0 < 2^59*g^2 by positivity) he
  obtain ⟨K,hK⟩ := exists_nat_gt (1024/ε)
  refine ⟨max N K,fun m s hs j => ?_⟩
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  rcases le_total (θ m) (2^59*g^2) with hl'|hh
  · exact hN m _ (ht m) hl' s hs₁ j
  apply (high_sum hg hl hu hu' hh s j).trans
  rw [mul_comm]
  exact (div_le_iff₀ he).mp (hK.le.trans (by exact_mod_cast hs₂))

end Bragg

end Kondo
