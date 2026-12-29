module

public import Kondo.FluctProfile

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

/-- Fluctuation bounds in both ensembles, valid for all nonnegative
couplings. The temperature may approach its limit along the boxes. -/
theorem cube_fluctuations (g u T : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) :
    let A := fun m => H (ordering _) (cubeJ m) g u
    (∀ (m : ℕ) (c : Bool) (h a : ℝ), 0 < h → 0 ≤ a →
      let n := (Fintype.card (Cube m):ℝ)
      let b := gibbs (A m) T c (M cubeColor*M cubeColor) / n^2
      2*a*b ≤ (a^2+b)*((freeBox g u T 0 c m - freeBox g u T h c m)/h) +
        (g/(4*n)+T*(a+1/4-b))/(n*h)) ∧
    ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 T) →
      (∀ e : ℝ, cubeMagnetization g u T ^ 2 < e →
        ∀ᶠ m in atTop, ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
          |gibbs (A m) (θ m) c (M f*M f)/(Fintype.card (Cube m):ℝ)^2| < e) ∧
      (cubeMagnetization g u T = 0 → ∀ (c : ℕ → Bool) (f : ∀ m, Cube m → ℝ),
        (∀ m i, |f m i| ≤ 1) → Tendsto (fun m => gibbs (A m) (θ m) (c m) (M (f m)*M (f m)) /
          (Fintype.card (Cube m):ℝ)^2) atTop (𝓝 0)) := by
  exact ⟨fun m c _ _ hh ha => Fluct.finite hg hu ht hh c m ha,
    fun _ hl => ⟨fun _ he => Fluct.profile_upper hg hu ht hl he,
      fun hz c _ hf => Fluct.profile_vanish hg hu ht hl hz c hf⟩⟩

end Kondo
