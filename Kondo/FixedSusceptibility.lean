module

public import Kondo.CubeSusceptibilityLimit
public import Kondo.FixedVariance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

set_option exponentiation.threshold 1024

/-- A volume-squared lower bound on the zero-field staggered
susceptibility throughout the cold interval and a volume upper bound on
the hot side for symmetric grand-canonical states. -/
theorem cube_fixed_u_susceptibility (m : ℕ) (g u T : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^72)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^253) (ht : 0 < T) :
    let n := (Fintype.card (Cube m):ℝ)
    let A := H (ordering _) (cubeJ m) g u
    let χ := fun (f : Cube m → ℝ) (c : Bool) =>
      deriv (fun h : ℝ => gibbs (A-h • M f) T c (M f)) 0
    (10^64 ≤ m → 2*10^21 ≤ (m:ℝ)*g → T ≤ g^2/160 →
      0.0004/(T+235*g^2/n) ≤ χ cubeColor false/n^2) ∧
    (2^59*g^2 ≤ T → T*χ cubeColor false ≤ 1024*n) ∧
    (g ≤ 1/2^250 → ∀ f : Cube m → ℝ,
      gibbs A T false (M f*M f) - T*χ f false ∈
        Set.Icc (0:ℝ) (0.094*g^2*(∑ i, f i^2)/(6*T))) ∧
    (g ≤ 1/2^250 → 2^59*g^2 ≤ T → 10^64 ≤ m → 2*10^21 ≤ (m:ℝ)*g →
      ∀ (c : Bool) (f : Cube m → ℝ), (∀ i, |f i| ≤ 1) →
        T*χ f c ≤ 15.012*n*(1+Real.log (n+1))) := by
  intro n A χ
  refine ⟨fun hm he hT => Kubo.cold hg hl hu hu' ht hT ⟨hm,he⟩,
    fun hT => Kubo.hot hg hl hu hu' hT m,fun hs => Kubo.fine hg hs hu hu' ht m,?_⟩
  intro hs hc hm he c f hf
  have h := (Kubo.spin cube_symm hg.le ht (Fluct.zero_pos hg.le hu ht c m) f).2.2.1
  exact (sub_nonneg.mp h).trans
    ((cube_fixed_u_variance g u T hg (hs.trans (by norm_num)) hu (hu'.trans (by norm_num)) hc m _ (ordering_injective _) c f hf).2 hm he)

end Kondo
