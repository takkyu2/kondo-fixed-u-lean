module

public import Kondo.LiebFilter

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

variable (L : Levels A)

def cost := (Real.sqrt (Real.pi/512) * (64*Real.exp 512)) / area

theorem cost_pos : 0 < cost := by
  unfold cost
  have := area_pos
  positivity

theorem absorb (t : ℝ) :
    weight t * growth 64 |t| ≤ Real.exp (-512*t^2) * (64*Real.exp 512) := by
  unfold weight growth
  rw [mul_left_comm,mul_left_comm (Real.exp _),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (|t|-1),sq_abs t]

theorem weight_bound {F : ℝ → ℝ} {y : ℝ} (hq : 0 ≤ q)
    (h : ∀ t, |F t| ≤ growth 64 |t| * q)
    (hi : Integrable (fun t => weight t * F t)) (he : ∫ t, weight t * F t = area * y) :
    |y| ≤ cost*q := by
  apply le_of_mul_le_mul_left _ area_pos
  rw [← abs_of_pos area_pos,← abs_mul,← he]
  refine abs_integral_le_integral_abs.trans ?_
  have hg := ((integrable_exp_neg_mul_sq
    (by norm_num : (0:ℝ) < 512)).mul_const (64*Real.exp 512)).mul_const q
  refine (integral_mono hi.abs hg fun t => ?_).trans_eq ?_
  · simp only [abs_mul,abs_of_pos (show 0 < weight t from Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (h t) (Real.exp_pos _).le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (absorb t) hq)
  rw [integral_mul_const,integral_mul_const,integral_gaussian,abs_of_pos area_pos,cost]
  have := area_pos
  field_simp

theorem filter_bound (φ : Probe V) (X : Op V) (r : ℝ) (hq : 0 ≤ q)
    (h : ∀ t, |φ (wave L r t X)| ≤ growth 64 |t| * q) :
    |φ (blur L r X)| ≤ cost*q := by
  obtain ⟨hi,he⟩ := convolution L φ X r
  exact weight_bound hq h hi he

theorem wave_cost (φ : Probe V) (X : Op V) (r t : ℝ) (q : ℝ)
    (hr : |φ (waveRe L t X)| ≤ growth 32 |t| * q)
    (hi : |φ (waveIm L t X)| ≤ growth 32 |t| * q) :
    |φ (wave L r t X)| ≤ growth 64 |t| * q := by
  rw [wave_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hr)
    ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans hi)).trans_eq
    (by unfold growth; ring)

theorem blur_cap (hx : Cap X 2) (r : ℝ) : Cap (blur L r X) cost := by
  refine from_tests cost_pos.le (fun φ q hq hf => filter_bound L φ X r hq fun t => ?_)
  have he : q*(2*2) ≤ growth 32 |t| * q := by
    unfold growth
    nlinarith [mul_le_mul_of_nonneg_right (Real.one_le_exp
      (by positivity : 0 ≤ 1024 * |t|)) hq]
  exact wave_cost L φ X r t q ((hf (wave_cap L t hx).1).trans he)
    ((hf (wave_cap L t hx).2).trans he)

theorem smooth_ripple (L : Levels (H o J g u)) (h : Grid o J g u) (hx : Local o p X) (r : ℝ) :
    Ripple o p (blur L r X) cost := by
  intro φ q hq hf
  refine filter_bound L (detect o p φ) X r hq fun t => ?_
  obtain ⟨hr,hi⟩ := propagate L h t hx
  exact wave_cost L _ _ _ _ q (hr φ q hq hf) (hi φ q hq hf)

end Lieb

end Kondo
