module

public import Kondo.SurgeBudget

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

open MeasureTheory

theorem normalization : Real.sqrt (Real.pi/512) * (1/3) ≤ area * (12/25) := by
  have := Real.pi_pos
  apply le_of_sq_le_sq _ (mul_nonneg area_pos.le (by norm_num))
  rw [area,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith

theorem defect (L : Levels A) (hx : Cap (comm A X) 8) :
    Cap (blur L 0 X - X) (12/25) := by
  refine from_tests (by norm_num) (fun φ q hq hf => ?_)
  have hw (t : ℝ) : Lieb.wave L 0 t X = waveRe L t X := by simp [wave_eq]
  obtain ⟨hi,he⟩ := convolution L φ X 0
  simp only [hw] at hi he
  have hm : Integrable (fun t => Lieb.weight t * φ X) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1024)).mul_const _
  have hc : ∫ t, Lieb.weight t * φ X = area * φ X := by
    rw [integral_mul_const]
    unfold Lieb.weight area
    rw [integral_gaussian]
  apply le_of_mul_le_mul_left _ area_pos
  rw [← abs_of_pos area_pos,← abs_mul,map_sub,mul_sub,← he,← hc,← integral_sub hi hm]
  refine abs_integral_le_integral_abs.trans ?_
  have hg := ((integrable_exp_neg_mul_sq
    (by norm_num : (0:ℝ) < 512)).mul_const (1/3:ℝ)).mul_const q
  refine (integral_mono (hi.sub hm).abs hg fun t => ?_).trans ?_
  · simp only [Pi.sub_apply,← mul_sub,abs_mul,abs_of_pos (show 0 < Lieb.weight t from Real.exp_pos _)]
    have hh := wave_diff L hx hf t
    have h1 : 0 ≤ Lieb.weight t := (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_left hh h1).trans
      (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (attenuate t) hq))
  rw [integral_mul_const,integral_mul_const,integral_gaussian,abs_of_pos area_pos,← mul_assoc area]
  exact mul_le_mul_of_nonneg_right normalization hq

end Surge

end Kondo
