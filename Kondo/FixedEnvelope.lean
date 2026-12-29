module

public import Kondo.MomentCostLimit
public import Kondo.SpinDecoupling

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- An upper bound on the order parameter and on zero-field fluctuations.
A finite-volume pressure inequality underlies the right-derivative bound. -/
theorem cube_fixed_u_envelope (g u T : ℝ) (hg : 0 < g) (hl : g < 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) :
    T * cubeMagnetization g u T ^ 2 ≤ 0.141*g^2 ∧
    (∀ s : ℝ, 0 < s → s * cubeMagnetization g u T ≤ 0.282*g^2 + s^2/(8*T)) ∧
    ∀ θ : ℕ → ℝ, Tendsto θ atTop (𝓝 T) →
      ∀ e : ℝ, 0.141*g^2/T < e →
        ∀ᶠ m in atTop, ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
          let A := H (ordering _) (cubeJ m) g u
          |gibbs A (θ m) c (M f*M f)/(Fintype.card (Cube m):ℝ)^2| < e := by
  have hx := MomentCost.envelope hg hl hu hu' ht
  refine ⟨hx,fun _ hs => MomentCost.support hg hl hu hu' ht hs,?_⟩
  intro θ hθ e he
  exact Fluct.profile_upper hg.le hu ht hθ (((le_div_iff₀' ht).mpr hx).trans_lt he)

end Kondo
