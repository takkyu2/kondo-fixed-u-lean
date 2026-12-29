module

public import Kondo.NeelEnds

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CubicTail

open Bragg

variable {ω : ∀ m, Op (Cube m) →ₗ[ℝ] ℝ} {φ : ℕ → ℕ}
  {W : Site → Site → ℝ} {b : ℝ} {g u T : ℝ}

set_option exponentiation.threshold 1024

variable (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ 1/2^253)

include hg hl hu hu'

theorem border (p : ℝ → ℝ)
    (hp : ∀ t, 0 < t → p t ∈ Set.Icc (lower g u t) (upper g u t)) :
    let B := {t | 0 < t ∧ t ∈ frontier (ordered p)}
    let F := fun z : ℝ × ℝ => freeBulk g u z.1 z.2
    IsCompact B ∧ IsLeast B (sInf {t | 0 < t ∧ p t = 0}) ∧ IsGreatest B (endpoint p) ∧
    ∀ t ∈ B, t ∈ Set.Icc (g^2/160) (cubeTc g u) ∧
      (¬ ContDiffAt ℝ 1 F (t,0)) ∧ (¬ AnalyticAt ℝ F (t,0)) := by
  have hn : ∀ t, 0 < t → 0 ≤ p t :=
    fun t ht => (laws hg hl hu hu' ht).1.trans (hp t ht).1
  have hc : ∀ t, 0 < t → t ≤ g^2/160 → 0 < p t :=
    fun t ht hc => lt_of_lt_of_le (by norm_num)
      (((laws hg hl hu hu' ht).2.2.2 hc).trans (hp t ht).1)
  have hh : ∀ t, 2^59*g^2 ≤ t → p t = 0 := by
    intro t h
    have ht := lt_of_lt_of_le (by positivity) h
    have hs := (hp t ht).2.trans (laws hg hl hu hu' ht).2.2.1
    rw [(cube_fixed_u_window u hu hu' g ⟨hg,hl⟩).2.2.1 _ h] at hs
    exact le_antisymm (by linarith only [hs]) (hn t ht)
  obtain ⟨hw,hs,hi,hb,_⟩ := Tiling.thermal_frontier (by positivity) (by positivity) hn hc hh
  have hq : ordered p ⊆ ordered (cubeMagnetization g u) :=
    fun t ht => (inclusion hg hl hu hu').2 ⟨ht.1,ht.2.trans_le (hp t ht.1).2⟩
  have hu₁ : ordered (cubeMagnetization g u) ⊆ Set.Iic (cubeTc g u) :=
    fun t ht => le_of_not_gt fun h =>
      ht.2.ne' ((cube_fixed_u_transition g u hg hl hu hu').2.2.2.2.2.1 t h)
  refine ⟨hs,hi,hb,fun t ht => ?_⟩
  have hn' := closure_mono hq ht.2.1
  exact ⟨⟨(hw ht).1,closure_minimal hu₁ isClosed_Iic hn'⟩,
    Tiling.singularity (Tiling.cusp_near hg.le hu hn')⟩

end CubicTail

end Kondo
