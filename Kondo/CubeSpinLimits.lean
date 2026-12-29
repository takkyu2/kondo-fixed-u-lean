module

public import Kondo.SurgeSigns

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- The zero-field order tests agree between ensembles at every limiting
positive temperature, even when the choice of ensemble varies by volume.
This concerns positivity and does not require equality of the moments. -/
theorem cube_spin_limits (u : ℝ) (hu : 0 < u) :
    ∃ C : ℝ → ℝ, ∀ T, 0 < T → 1 ≤ C T ∧ ContinuousAt C T ∧
    ∀ g : ℝ, 0 ≤ g → 3*g/4+u/2 ≤ 1 →
    ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 T) → ∀ c d : ℕ → Bool,
    let A := fun m => H (ordering _) (cubeJ m) g u
    let n := fun m => (Fintype.card (Cube m):ℝ)
    let r := fun m (h : ℝ) => gibbs (A m-h • M cubeColor) (θ m) (c m) (M cubeColor)
    let a := fun m => θ m * deriv (r m) 0 / (n m)^2
    let b := fun (e : ℕ → Bool) m => gibbs (A m) (θ m) (e m) (M cubeColor*M cubeColor) / (n m)^2
    liminf a atTop = liminf (b c) atTop ∧ limsup a atTop = limsup (b c) atTop ∧
    liminf (b c) atTop ≤ C T * liminf (b d) atTop ∧
    limsup (b c) atTop ≤ C T * limsup (b d) atTop ∧
    (0 < liminf a atTop ↔ 0 < liminf (b d) atTop) ∧
    (0 < limsup a atTop ↔ 0 < limsup (b d) atTop) := by
  refine ⟨Surge.factor u,fun T ht =>
    ⟨(Surge.majorant hu ht).1,Surge.continuous_factor hu ht,?_⟩⟩
  intro g hg hc θ hθ c d A n r a b
  have hl : liminf a atTop = liminf (b c) atTop ∧ limsup a atTop = limsup (b c) atTop :=
    (Kubo.limits hg hu.le ht hθ c).2
  have h := Surge.compare_limits hg hu hc ht hθ c d
  refine ⟨hl.1,hl.2,h.1,h.2,?_⟩
  rw [hl.1,hl.2]
  exact Surge.positive_limits hg hu hc ht hθ c d

end Kondo
