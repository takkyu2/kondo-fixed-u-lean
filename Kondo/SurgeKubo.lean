module

public import Kondo.SurgeSchur
public import Kondo.CubeSpinComparison

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

variable {m : ℕ}

theorem profile_rate (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (c : Bool) (f : Cube m → ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hb : a ≤ bulk m g u T c (M f*M f)) (he : g/4 * ∑ i, f i^2 ≤ p*a) :
    a/(T+p) ≤ deriv (Kubo.curve g u T c f) 0 := by
  have hz : dirichlet (H (ordering _) (cubeJ m) g u) (bulk m g u T c) (M f) ≤
      p*bulk m g u T c (M f*M f) := by
    have hx := f_sum_bound (ordering _) (cubeJ m) g u f hg (Measurement.active hg hu ht c m)
    refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left hb hp))
    unfold dirichlet bulk
    rw [Nat.cast_ofNat]
    linarith only [hx]
  have hr := Kubo.spin_rate cube_symm ht (Fluct.zero_pos hg hu ht c m) f
  exact le_trans (div_le_div_of_nonneg_right hb (by positivity))
    (Kubo.optimized ht (ha.trans hb) hp hz hr.2)

theorem uniform_rate (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool) (m : ℕ) :
    (Fintype.card (Cube m):ℝ)/4 / (T+g) ≤ Kubo.total g u T c m := by
  refine profile_rate hg hu ht c cubeColor (by positivity) hg (mass_floor hg hu ht c m) ?_
  simp only [sq (cubeColor _),(cube_bip m).1,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact le_of_eq (by ring)

theorem cap_rate (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T)
    (c : Bool) (h : ∀ j : Cube m, row g u T c j ≤ a) (f : Cube m → ℝ) :
    let b := bulk m g u T c (M f*M f)
    T*deriv (Kubo.curve g u T c f) 0 ∈ Set.Icc 0 b ∧ b ≤ a * ∑ i, f i^2 := by
  have he := (Kubo.spin cube_symm hg ht (Fluct.zero_pos hg hu ht c m) f).2
  exact ⟨⟨he.1,sub_nonneg.mp he.2.1⟩,row_estimate (Measurement.active hg hu ht c m) h f⟩

end Surge

end Kondo
