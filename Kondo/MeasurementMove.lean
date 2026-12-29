module

public import Kondo.MeasurementBridge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d v : ℝ} {θ : ℕ → ℝ}

set_option exponentiation.threshold 1024

theorem blend (hg : 0 < g) (hl : g ≤ 1/2^73) (ht : 0 < T) :
    let h := 2*T*(g/32)
    let s := 0.08*T
    0 < h ∧ h ≤ 2^23*g*T ∧ h < s ∧
      ∃ v, (s-h)*v = s*g ∧ g ≤ v ∧ v ≤ 1.001*g ∧ v ≤ 1/2^72 := by
  intro h s
  have hh : 0 < h := by unfold h; positivity
  have he : h ≤ 2^23*g*T := by unfold h; linarith only [mul_pos hg ht]
  have hs : h < s := by
    unfold h s
    linarith only [mul_le_mul_of_nonneg_right hl ht.le,ht]
  refine ⟨hh,he,hs,s*g/(s-h),mul_div_cancel₀ _ (sub_pos.mpr hs).ne',?_⟩
  have hx : s*g/(s-h) ≤ 1.001*g := by
    rw [div_le_iff₀ (sub_pos.mpr hs)]
    unfold h s
    linarith only [mul_le_mul_of_nonneg_right hl (mul_pos hg ht).le,mul_pos hg ht]
  refine ⟨?_,hx,hx.trans (by linarith only [hl])⟩
  rw [le_div_iff₀ (sub_pos.mpr hs)]
  linarith only [mul_pos hg hh]

theorem scale {x : ℝ} (hg : 0 < g) (hl : g ≤ 1/2^73) (ht : 0 < T)
    (hc : 360*g^2 ≤ T) (hv : v ≤ 1.001*g)
    (hx : let h := 2*T*(g/32)
          let s := 0.08*T
          x ≤ 256*h/T*h ∨ s*x ≤ h*(0.282*g*v + s^2/(8*T))) :
    (x + g*(g/32)^2)/(2*T*(g/32)) ≤ 0.01988 := by
  rw [div_le_iff₀ (by positivity)]
  have hd : x ≤ 0.01982*(2*T*(g/32)) := by
    rcases hx with hx|hx
    · rw [show 256*(2*T*(g/32))/T = 16*g by field_simp;ring] at hx
      linarith only [hx,mul_le_mul_of_nonneg_right hl (mul_pos hg ht).le,mul_pos hg ht]
    rw [show (0.08*T)^2/(8*T) = 0.0008*T by field_simp;ring] at hx
    apply le_of_mul_le_mul_left _ ht
    linarith only [hx,mul_le_mul_of_nonneg_right hc (mul_pos hg ht).le,
      mul_le_mul_of_nonneg_right hv (mul_pos hg (mul_pos hg ht)).le,
      mul_pos hg (sq_pos_of_pos ht)]
  linarith only [hd,mul_le_mul_of_nonneg_right hc hg.le,pow_pos hg 3]

end Measurement

end Kondo
