module

public import Kondo.FixedTails

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- The last temperatures with positive zero-field order in every local
limit and in at least one local limit both lie below the magnetic endpoint.
Every selection between the two tails also has a singular frontier. -/
theorem cube_fixed_u_neel (g u : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) :
    let ω := fun (T : ℝ) m => gibbs (H (ordering _) (cubeJ m) g u) T false
    let b := fun (T : ℝ) m => ω T m (M cubeColor*M cubeColor)/(Fintype.card (Cube m):ℝ)^2
    let l := fun T => liminf (b T) atTop
    let r := fun T => limsup (b T) atTop
    let ordered := fun p : ℝ → ℝ => {t | 0 < t ∧ 0 < p t}
    let F := fun z : ℝ × ℝ => freeBulk g u z.1 z.2
    g^2/160 ≤ sSup (ordered l) ∧ sSup (ordered l) ≤ sSup (ordered r) ∧
    sSup (ordered r) ≤ cubeTc g u ∧ cubeTc g u ≤ 2^59*g^2 ∧
    ∀ p : ℝ → ℝ, (∀ t, 0 < t → p t ∈ Set.Icc (l t) (r t)) →
      let B := {t | 0 < t ∧ t ∈ frontier (ordered p)}
      IsCompact B ∧ IsLeast B (sInf {t | 0 < t ∧ p t = 0}) ∧ IsGreatest B (sSup (ordered p)) ∧
      ∀ t ∈ B, t ∈ Set.Icc (g^2/160) (cubeTc g u) ∧
        (¬ ContDiffAt ℝ 1 F (t,0)) ∧ (¬ AnalyticAt ℝ F (t,0)) := by
  obtain ⟨h₁,h₂,h₃⟩ := CubicTail.chain hg hl hu hu'
  exact ⟨h₁,h₂,h₃,(cube_fixed_u_window u hu hu' g ⟨hg,hl⟩).2.2.2.2,CubicTail.border hg hl hu hu'⟩

end Kondo
