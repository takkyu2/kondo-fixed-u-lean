module

public import Kondo.SurgeBorder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- The canonical lower and upper zero-field ordering sets coincide
separately with their grand-canonical counterparts. The same holds under
any choice of ensemble by volume. Every intervening selection has a
singular positive-temperature frontier. -/
theorem cube_fixed_u_canonical_neel (g u : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 < u) (hu' : u ≤ 1/2^253) (c : ℕ → Bool) :
    let ω := fun (d : ℕ → Bool) (T : ℝ) m => gibbs (H (ordering _) (cubeJ m) g u) T (d m)
    let b := fun d T m => ω d T m (M cubeColor*M cubeColor)/(Fintype.card (Cube m):ℝ)^2
    let l := fun d T => liminf (b d T) atTop
    let r := fun d T => limsup (b d T) atTop
    let ordered := fun p : ℝ → ℝ => {t | 0 < t ∧ 0 < p t}
    let F := fun z : ℝ × ℝ => freeBulk g u z.1 z.2
    ordered (l c) = ordered (l (fun _ => false)) ∧
    ordered (r c) = ordered (r (fun _ => false)) ∧
    g^2/160 ≤ sSup (ordered (l c)) ∧ sSup (ordered (l c)) ≤ sSup (ordered (r c)) ∧
    sSup (ordered (r c)) ≤ cubeTc g u ∧ cubeTc g u ≤ 2^59*g^2 ∧
    ∀ p : ℝ → ℝ, (∀ t, 0 < t → p t ∈ Set.Icc (l c t) (r c t)) →
      let B := {t | 0 < t ∧ t ∈ frontier (ordered p)}
      IsCompact B ∧ IsLeast B (sInf {t | 0 < t ∧ p t = 0}) ∧ IsGreatest B (sSup (ordered p)) ∧
      ∀ t ∈ B, t ∈ Set.Icc (g^2/160) (cubeTc g u) ∧
        (¬ ContDiffAt ℝ 1 F (t,0)) ∧ (¬ AnalyticAt ℝ F (t,0)) := by
  intro ω b l r ordered F
  have hc : 3*g/4+u/2 ≤ 1 := by linarith only [hl,hu']
  have he : ordered (l c) = ordered (l (fun _ => false)) ∧
      ordered (r c) = ordered (r (fun _ => false)) :=
    Surge.equal_sets hg.le hu hc c (fun _ => false)
  refine ⟨he.1,he.2,?_⟩
  rw [he.1,he.2]
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := cube_fixed_u_neel g u hg hl hu.le hu'
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  intro p hp
  obtain ⟨q,hq,hpos,hzero⟩ := Surge.realize hg hl hu hu' c p hp
  have h := CubicTail.border hg hl hu.le hu' q hq
  simp only [CubicTail.endpoint,hpos,hzero] at h
  exact h

end Kondo
