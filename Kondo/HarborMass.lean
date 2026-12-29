module

public import Kondo.HarborContrast

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Harbor

open Bragg Kondo.Cubic Kondo.DOS Surge Lieb

variable {g u T ε δ D : ℝ} {m : ℕ} {s : Finset (Cube m)} {c : Bool}

theorem test_site {V : Type} [Fintype V] [dv : DecidableEq V]
    {ω : Probe V} (hw : State ω) (f : V → ℝ) (j : V) :
    ω (M f * atSite j locZ) ^ 2 ≤ ω (M f * M f) * (1/4) := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have h := hw.cs (M f) (atSite j locZ)
  have he : ω (atSite j locZ * atSite j locZ) = 1/4 := hw.zz_self j
  rwa [M_trans,lift_transpose,z_trans,he] at h

theorem site_bound {ω : Probe (Cube m)} (hw : State ω) (s : Finset (Cube m))
    (j : Cube m) :
    (contrast s (column ω j))^2 ≤ ω (M (profile s) * M (profile s)) * (1/4) := by
  rw [← cross,mul_pow,sq (cubeColor j),(cube_bip m).1,one_mul]
  exact test_site hw _ _

theorem mean (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool) (j : Cube m) :
    τ (column (bulk m g u T c) j) = Bragg.mass (bulk m g u T c) := by
  have hw : State (bulk m g u T c) := Measurement.active hg hu ht c m
  have he (i : Cube m) : column (bulk m g u T c) j i = |zz (bulk m g u T c) j i| := by
    rw [hw.spin_form.2.1 j i]
    have hn : 0 ≤ column (bulk m g u T c) j i := (cube_thermal_sign m g u T hg hu ht).2 c i j
    conv_lhs =>
      rw [← abs_of_nonneg hn,column,abs_mul,abs_mul,Bragg.color_abs,Bragg.color_abs,one_mul,one_mul]
  simp only [Bragg.mass,row_mass hg hu ht c j,τ,he,Surge.row]
  have hn := volume m
  field_simp

theorem cost (hg : 0 < g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    (c : Bool) (s : Finset (Cube m)) (j : Cube m) :
    |(∑ i ∈ s, column (bulk m g u T c) j i) - s.card*Bragg.mass (bulk m g u T c)| ^ 2 ≤
      factor u T * (state m g u T (M (profile s)*M (profile s)) + 2*s.card) * (1/4) := by
  rw [sq_abs,← mean hg.le hu.le ht c j]
  apply (site_bound (Measurement.active hg.le hu.le ht c m) s j).trans
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  have hf := (majorant hu ht).1
  cases c
  · apply le_trans _ (le_mul_of_one_le_left _ hf)
    · exact le_add_of_nonneg_right (by positivity)
    exact add_nonneg (moment_nn (legal m g u ht) _) (by positivity)
  exact (spin_pair hg.le hu hc ht (profile s)).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (norm s) _) (zero_le_one.trans hf))

end Harbor

end Kondo
