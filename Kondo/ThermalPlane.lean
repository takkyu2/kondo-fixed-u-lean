module

public import Kondo.ThermalSlope
public import Kondo.TileBulk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {g u T S : ℝ}

/-- The entropy per site and the measured moment give a common tangent
plane for changes in both temperature and applied field. -/
theorem finite_plane (ht : 0 < T) (g u h : ℝ) (m : ℕ) :
    ∃ a ∈ Set.Icc (0:ℝ) (Real.log 8), ∀ S : ℝ, 0 < S → ∀ b : ℝ,
      density g u S b m ≤ density g u T h m + (h-b)*moment g u T h m + (T-S)*a := by
  have hz := magnetic_symm m g u h
  obtain ⟨r,he,hr⟩ := Thermo.plane hz ht
  have hv := Cubic.volume m
  refine ⟨r / (Fintype.card (Cube m):ℝ), ⟨div_nonneg he.1 hv.le,?_⟩,?_⟩
  · rw [div_le_iff₀ hv,mul_comm]
    exact he.2
  intro S hs b
  have hx := hr S hs _ (magnetic_symm m g u b)
  have hj : magnetic m g u b - magnetic m g u h = (h-b) • M cubeColor := by
    rw [magnetic,magnetic,sub_sub_sub_cancel_left,sub_smul]
  rw [hj,map_smul,smul_eq_mul] at hx
  simp only [density,moment,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right hx hv.le

theorem finite_gain (ht : 0 < T) (hs : 0 < S) (g u h b : ℝ) (m : ℕ) :
    density g u S b m - density g u T h m ≤ |T-S| * Real.log 8 + |h-b|/2 := by
  obtain ⟨a,ha,hx⟩ := finite_plane ht g u h m
  have he := mul_le_mul (le_abs_self (T-S)) ha.2 ha.1 (abs_nonneg _)
  have hj := (le_abs_self ((h-b)*moment g u T h m)).trans
    ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (moment_bound ht g u h m) (abs_nonneg _)))
  linarith only [hx S hs b,he,hj]

theorem bulk_change (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hs : 0 < S) (h b : ℝ) :
    |freeBulk g u T h - freeBulk g u S b| ≤ |T-S| * Real.log 8 + |h-b|/2 := by
  rw [bulk_eq hg hu ht,bulk_eq hg hu hs]
  apply le_of_tendsto ((limit_law ht g u h).sub (limit_law hs g u b)).abs
  refine Eventually.of_forall (fun m => ?_)
  rw [abs_le]
  constructor
  · linarith only [finite_gain ht hs g u h b m]
  simpa only [abs_sub_comm S T,abs_sub_comm b h] using finite_gain hs ht g u b h m

end Tiling

end Kondo
