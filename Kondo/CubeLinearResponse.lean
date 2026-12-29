module

public import Kondo.KuboWindow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- The derivative of total magnetization and a double-commutator
bound on its difference from the equal-time variance. Both ensembles,
arbitrary field strength and arbitrary real site profiles are allowed. -/
theorem cube_linear_response (m : ℕ) (g u T : ℝ) (hg : 0 ≤ g)
    (hu : 0 ≤ u) (ht : 0 < T) (f : Cube m → ℝ) (c : Bool) :
    let A := H (ordering _) (cubeJ m) g u
    let ω := fun h : ℝ => gibbs (A-h • M f) T c
    let r := fun h => ω h (M f)
    (∀ h, HasDerivAt r (deriv r h) h ∧
      T*deriv r h ∈ Set.Icc (0:ℝ) ((∑ i, |f i|)^2/4) ∧
      ω h (M f*M f) - r h ^ 2 - T*deriv r h ∈ Set.Icc (0:ℝ) (g*(∑ i, f i^2)/(24*T))) ∧
    (∀ x y, |r y - r x| ≤ ((∑ i, |f i|)^2/(4*T))*|y-x|) ∧
    let z := dirichlet A (ω 0) (M f)
    let b := ω 0 (M f*M f)
    b - T*deriv r 0 ∈ Set.Icc (0:ℝ) (z/(6*T)) ∧
      ∀ d ∈ Set.Icc (0:ℝ) (1/2), 2*d*b-d^2*z/T ≤ T*deriv r 0 := by
  intro A ω r
  refine ⟨Kubo.linear hg hu ht f c,Kubo.lipschitz hg hu ht f c,?_⟩
  have he : ω 0 = gibbs A T c := by simp only [ω,zero_smul,sub_zero]
  rw [he]
  exact Kubo.spin_rate cube_symm ht (Fluct.zero_pos hg hu ht c m) f

end Kondo
