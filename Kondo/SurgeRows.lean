module

public import Kondo.SurgeInvariance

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

variable {m : ℕ} {c : Bool}

def row (g u T : ℝ) (c : Bool) (j : Cube m) :=
  ∑ i, |zz (bulk m g u T c) j i|

theorem row_floor (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (j : Cube m) :
    1/4 ≤ row g u T c j := by
  have hw : State (bulk m g u T c) := Measurement.active hg hu ht c m
  refine le_trans ?_ (single_le_sum (f := fun i => |zz (bulk m g u T c) j i|)
    (fun _ _ => abs_nonneg _) (mem_univ j))
  rw [hw.zz_self]
  exact le_abs_self _

theorem row_mass (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool) (j : Cube m) :
    bulk m g u T c (M cubeColor*M cubeColor) =
      Fintype.card (Cube m)*row g u T c j := by
  let ω := bulk m g u T c
  have hw : State ω := Measurement.active hg hu ht c m
  have he (k i : Cube m) : Bragg.column ω k i = |zz ω k i| := by
    rw [hw.spin_form.2.1 k i]
    have hn : 0 ≤ Bragg.column ω k i := (cube_thermal_sign m g u T hg hu ht).2 c i k
    conv_lhs =>
      rw [← abs_of_nonneg hn,Bragg.column,abs_mul,abs_mul,Bragg.color_abs,Bragg.color_abs,
        one_mul,one_mul]
  change ω _ = _
  rw [Bragg.mass_total]
  calc
    _ = ∑ _ : Cube m, row g u T c j := sum_congr rfl fun k _ => by
      simp only [he]
      exact same_row m g u T c k j
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

def factor (u T : ℝ) := 1 + Pinch.constant u T + 11 * scale u T

theorem majorant (hu : 0 < u) (ht : 0 < T) :
    1 ≤ factor u T ∧ Pinch.constant u T ≤ factor u T ∧ 11*scale u T ≤ factor u T := by
  unfold factor
  have h := constant_pos hu ht
  have h' := scale_positive hu ht
  exact ⟨by linarith,by linarith,by linarith⟩

theorem continuous_factor (hu : 0 < u) (ht : 0 < T) : ContinuousAt (factor u) T :=
  (continuousAt_const.add (Pinch.continuous hu ht)).add
    (continuousAt_const.mul (continuity hu ht))

theorem mass_floor (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool) (m : ℕ) :
    (Fintype.card (Cube m):ℝ) / 4 ≤ bulk m g u T c (M cubeColor*M cubeColor) := by
  rw [row_mass hg hu ht c (0 : Cube m),div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (row_floor hg hu ht _) (by positivity)

end Surge

end Kondo
