module

public import Kondo.CubeThermalTails

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- Any temperature between the lower and upper zero-field susceptibility
thresholds has exponent two. The ensemble can depend on the coupling, the
temperature and the box. -/
theorem cube_fixed_u_canonical_limit (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2^253)
    (c : ℝ → ℝ → ℕ → Bool) :
    let A := fun g m => H (ordering _) (cubeJ m) g u
    let χ := fun g T m => deriv
      (fun h : ℝ => gibbs (A g m-h • M cubeColor) T (c g T m) (M cubeColor)) 0
    let a := fun g T m => T*χ g T m/(Fintype.card (Cube m):ℝ)^2
    let L := fun g => sSup {t : ℝ | 0 < t ∧ 0 < liminf (a g t) atTop}
    let R := fun g => sSup {t : ℝ | 0 < t ∧ 0 < limsup (a g t) atTop}
    ∀ θ : ℝ → ℝ, (∀ᶠ g in 𝓝[>] (0:ℝ), θ g ∈ Set.Icc (L g) (R g)) →
      Asymptotics.IsTheta (𝓝[>] (0:ℝ)) θ (fun g => g^2) ∧
      Tendsto θ (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun g => Real.log (θ g) / Real.log g) (𝓝[>] (0:ℝ)) (𝓝 2) := by
  intro A χ a L R θ hθ
  apply cube_fixed_u_neel_limit u hu.le hu' θ
  obtain ⟨C,hC⟩ := cube_spin_limits u hu
  filter_upwards [hθ,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2^72 by positivity))] with g h hg hl
  have hc : 3*g/4+u/2 ≤ 1 := by linarith only [le_of_lt hl,hu']
  have he (t : ℝ) (ht : 0 < t) := ((hC t ht).2.2 g (le_of_lt hg) hc
    (fun _ => t) tendsto_const_nhds (c g t) (fun _ => false)).2.2.2.2
  have h₁ : {t | 0 < t ∧ 0 < liminf (a g t) atTop} =
      {t | 0 < t ∧ 0 < CubicTail.lower g u t} :=
    Set.ext fun t => and_congr_right fun ht => (he t ht).1
  have h₂ : {t | 0 < t ∧ 0 < limsup (a g t) atTop} =
      {t | 0 < t ∧ 0 < CubicTail.upper g u t} :=
    Set.ext fun t => and_congr_right fun ht => (he t ht).2
  unfold L R at h
  rw [h₁,h₂] at h
  exact h

end Kondo
