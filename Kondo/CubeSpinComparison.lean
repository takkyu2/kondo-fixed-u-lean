module

public import Kondo.SurgeCompare

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- At fixed positive temperature both ensembles give comparable staggered
moments and absolute correlation row sums. For arbitrary real profiles the
reverse inequality has an additional squared profile norm. -/
theorem cube_spin_comparison (u : ℝ) (hu : 0 < u) :
    ∃ C : ℝ → ℝ, ∀ T, 0 < T → 1 ≤ C T ∧ ContinuousAt C T ∧
    ∀ g : ℝ, 0 ≤ g → 3*g/4+u/2 ≤ 1 → ∀ m : ℕ,
    let ω := fun c => gibbs (H (ordering _) (cubeJ m) g u) T c
    let v := fun c (f : Cube m → ℝ) => ω c (M f*M f)
    (∀ f, v false f ≤ C T * v true f ∧
      v true f ≤ C T * (v false f + ∑ i, f i^2)) ∧
    ∀ c d, v c cubeColor ≤ C T * v d cubeColor ∧
      ∀ j, (∑ i, |zz (ω c) j i|) ≤ C T * ∑ i, |zz (ω d) j i| := by
  refine ⟨Surge.factor u,fun T ht =>
    ⟨(Surge.majorant hu ht).1,Surge.continuous_factor hu ht,?_⟩⟩
  intro g hg hc m ω v
  exact ⟨Surge.spin_pair hg hu hc ht,fun c d =>
    ⟨Surge.magnetic hg hu hc ht m c d,Surge.rows hg hu hc ht c d⟩⟩

end Kondo
