module

public import Kondo.KuboField
public import Kondo.BraggMass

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

theorem positive (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (f : Cube m → ℝ)
    (c : Bool) (h : ℝ) :
    0 < partitionQ (H (ordering _) (cubeJ m) g u-h • M f) T c := by
  have hp := Thermo.normal (hs cube_symm (ordering _) g u h f) T
  cases c
  · exact hp
  exact pos_of_mul_pos_right (hp.trans_le
    (insert_ratio (ordering_injective _) cube_symm (cube_bip m) hg hu ht f h)) (by positivity)

def curve (g u T : ℝ) (c : Bool) (f : Cube m → ℝ) :=
  field (H (ordering _) (cubeJ m) g u) (M f) T c

theorem monotone (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (f : Cube m → ℝ) (c : Bool) :
    Monotone (curve g u T c f) := by
  have he (s t : ℝ) := field_tangent (ordering _) (cubeJ m) f ht g u s t c
    (fun h => hs cube_symm _ _ _ h f) (positive hg hu ht f c)
  intro x y hx
  rcases hx.eq_or_lt with rfl|hlt
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  unfold curve field
  linarith only [he x y,he y x]

theorem square [dv : DecidableEq V] {ω : Op V →ₗ[ℝ] ℝ} (hw : State ω) (f : V → ℝ) :
    ω (M f*M f) ≤ (∑ i, |f i|)^2 / 4 := by
  rw [Bragg.expand]
  have he : (∑ i, |f i|)^2 / 4 = ∑ j, ∑ i, |f i| * |f j| * (1/4) := by
    simp only [← Finset.sum_mul,← Finset.mul_sum,sq]
    ring
  rw [he]
  refine sum_le_sum (fun j _ => sum_le_sum fun i _ => ?_)
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hw.zz_abs i j) (by positivity)

end Kubo

end Kondo
