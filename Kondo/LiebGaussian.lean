module

public import Kondo.LiebGrow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Lieb

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y : Op V} {g u T a b t p q d : ℝ}

open MeasureTheory

def weight (t : ℝ) := Real.exp (-1024*t^2)
def area := Real.sqrt (Real.pi/1024)
def smooth (r : ℝ) := Real.exp (-(r^2/4096))

theorem area_pos : 0 < area := by
  unfold area
  positivity

theorem absolute (r : ℝ) : Integrable (fun t => weight t * Real.cos (t*r)) := by
  refine (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1024)).mul_bdd
    (c := 1) (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem gauss (r : ℝ) :
    ∫ t, weight t * Real.cos (t*r) = area * smooth r := by
  let f (t : ℝ) := Complex.exp (Complex.I * r * t) * Complex.exp (-1024 * (t:ℂ)^2)
  have hi : Integrable f := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1024)).mono'
      (by unfold f; fun_prop) (Eventually.of_forall fun t => ?_)
    have he : (-1024:ℂ) * (t:ℂ)^2 = (((-1024:ℝ)*t^2:ℝ):ℂ) := by push_cast; rfl
    unfold f
    rw [he,← Complex.ofReal_exp]
    simp [Complex.norm_exp,-Complex.ofReal_exp]
  have he : ∫ t, f t = ((area * smooth r : ℝ) : ℂ) := by
    have hw : (Complex.ofReal Real.pi / 1024) ^ ((1:ℂ)/2) = (area:ℂ) := by
      rw [area,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    have hh := fourierIntegral_gaussian (b := (1024:ℂ)) (by norm_num) (r:ℂ)
    change (∫ t, f t) = _ at hh
    rw [hh,hw,smooth,Complex.ofReal_mul,Complex.ofReal_exp]
    push_cast
    congr 2
    ring
  have hc (t : ℝ) : Complex.reCLM (f t) = weight t * Real.cos (t*r) := by
    have hh : (-1024:ℂ) * (t:ℂ)^2 = (((-1024:ℝ)*t^2:ℝ):ℂ) := by push_cast; rfl
    unfold f
    rw [hh,← Complex.ofReal_exp]
    simp [Complex.exp_re,weight,mul_comm,-Complex.ofReal_exp]
  rw [← integral_congr_ae (Eventually.of_forall hc),Complex.reCLM.integral_comp_comm hi,he]
  simp

end Lieb

end Kondo
