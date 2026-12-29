module

public import Kondo.CubeLinearResponse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- Static and differential tests of order have the same liminf and
limsup at every positive limiting temperature, including in the exact
half-filled sector. The susceptibility here is extensive. -/
theorem cube_susceptibility_limit (g u T : ℝ) (hg : 0 ≤ g)
    (hu : 0 ≤ u) (ht : 0 < T) (θ : ℕ → ℝ) (hθ : Tendsto θ atTop (𝓝 T))
    (c : ℕ → Bool) :
    let A := fun m => H (ordering _) (cubeJ m) g u
    let n := fun m => (Fintype.card (Cube m):ℝ)
    let r := fun m (h : ℝ) => gibbs (A m-h • M cubeColor) (θ m) (c m) (M cubeColor)
    let a := fun m => θ m * deriv (r m) 0 / (n m)^2
    let b := fun m => gibbs (A m) (θ m) (c m) (M cubeColor*M cubeColor) / (n m)^2
    (∀ m, 0 < θ m → 0 ≤ a m ∧ a m ≤ b m ∧ b m ≤ 1/4 ∧ b m-a m ≤ g/(24*θ m)/n m) ∧
      Tendsto (fun m => b m-a m) atTop (𝓝 0) ∧
      liminf a atTop = liminf b atTop ∧ limsup a atTop = limsup b atTop := by
  exact ⟨fun m hm => Kubo.size hg hu hm (c m) m,Kubo.limits hg hu ht hθ c⟩

end Kondo
