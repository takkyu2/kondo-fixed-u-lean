module

public import Kondo.BraggDecay

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Bragg

set_option exponentiation.threshold 1024

/-- At fixed repulsion, all local ground-state limits have pointwise Néel
order. At each finite size both Gibbs ensembles converge to the same state. -/
theorem cube_fixed_u_ground (g u : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    let K := fun m => H (ordering _) (cubeJ m) g u
    (∀ m ω, Ground (K m) ω → ∀ (c : Bool) (X : Op (Cube m)),
      Tendsto (fun t => gibbs (K m) t c X) (𝓝[>] (0:ℝ)) (𝓝 (ω X))) ∧
    (∀ᶠ m in atTop, ∀ ω, Ground (K m) ω →
      0.0004 ≤ ω (M cubeColor * M cubeColor)/(Fintype.card (Cube m):ℝ)^2) ∧
    (∃ W, SpinLimit Cube cubeMod K W) ∧
    ∀ W, SpinLimit Cube cubeMod K W →
      ∃ b ∈ Set.Icc (0.0004:ℝ) (1/4), ∀ i,
        Tendsto (fun j => cubeSign i*cubeSign j*W i j) cofinite (𝓝 b) := by
  intro K
  have hc : 3*g/4+u/2 ≤ 1 := by linarith only [hl,hu']
  have hlow : ∀ᶠ m in atTop, ∀ ω, Ground (K m) ω → 0.0004 ≤ Bragg.mass ω := by
    filter_upwards [(cube_fixed_u_window u hu hu' g ⟨hg,hl⟩).1] with m hm
    exact fun _ h => ground_order hg hu hm h
  refine ⟨fun m _ hw c X => selected_limit (H_trans _ _ _ _ cube_symm)
    (cube_finite m g u hg hu) hw X c,hlow,(cube_bulk g u hg hu).1,?_⟩
  rintro W ⟨ω,φ,hw,hφ,hloc⟩
  obtain ⟨b,hb,hlim,ho⟩ := (Rows.ground hg hu hc hw).limit hφ (fun m => (hw m).1.1) hloc
  refine ⟨b,⟨ge_of_tendsto hlim ?_,hb.2⟩,ho⟩
  filter_upwards [hφ.tendsto_atTop.eventually hlow] with n hn
  exact hn _ (hw _)

end Kondo
