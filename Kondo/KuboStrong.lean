module

public import Kondo.KuboOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open Reduction.SectorField OrderingField Tiling

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {T g u h : ℝ} {c : Bool} {m : ℕ}

theorem linear (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (f : Cube m → ℝ) (c : Bool)
    (h : ℝ) :
    let r := curve g u T c f
    let ω := gibbs (H (ordering _) (cubeJ m) g u-h • M f) T c
    HasDerivAt r (deriv r h) h ∧
      T*deriv r h ∈ Set.Icc (0:ℝ) ((∑ i, |f i|)^2/4) ∧
      ω (M f*M f) - r h ^ 2 - T*deriv r h ∈ Set.Icc (0:ℝ) (g*(∑ i, f i^2)/(24*T)) := by
  intro r ω
  have hz := positive hg hu ht f c h
  obtain ⟨he,hs'⟩ := measure cube_symm hg ht f hz
  refine ⟨he,⟨mul_nonneg ht.le (monotone hg hu ht f c).deriv_nonneg,?_⟩,hs'⟩
  have hh : 0 ≤ ω (M f*M f) - r h ^ 2 - T*deriv r h := hs'.1
  exact (sub_nonneg.mp hh).trans ((sub_le_self _ (sq_nonneg _)).trans
    (square (Fluct.active (hs cube_symm _ _ _ _ f) hz) f))

theorem lipschitz (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (f : Cube m → ℝ) (c : Bool) (x y : ℝ) :
    |curve g u T c f y - curve g u T c f x| ≤ ((∑ i, |f i|)^2/(4*T))*|y-x| := by
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs (y-x)]
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Set.univ)
    (fun s _ => (linear hg hu ht f c s).1.hasDerivWithinAt) _ (convex_univ) (Set.mem_univ _)
    (Set.mem_univ _)
  intro s _
  rw [Real.norm_eq_abs,abs_of_nonneg (monotone hg hu ht f c).deriv_nonneg,← div_div,
    le_div_iff₀ ht,mul_comm]
  exact (linear hg hu ht f c s).2.1.2

end Kubo

end Kondo
