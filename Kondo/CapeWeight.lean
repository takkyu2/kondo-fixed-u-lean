module

public import Kondo.CapeMap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

variable {p : ℝ}

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

def Mild (ω : Op V →ₗ[ℝ] ℝ) (g p : ℝ) :=
  ∀ w : V → ℝ, (∀ i, |w i| ≤ 1) → ∀ t, 0 < t → t ≤ 2^23*g →
  ω (twist w t) ≠ 0 → ∀ i, |read ω w t i| ≤ (p/2)*t

theorem Mild.site (H : Mild ω g p) (hω : State ω) (hf : ∀ i, |f i| ≤ 1)
    (ht : 0 < t) (hl : t ≤ 2^23*g) (i : V) :
    |ω (atSite i locZ * weight f t)| ≤ (p/2)*t*moment ω f t := by
  obtain ⟨c,hc,he⟩ := factor_weight ht f
  have hp := moment_positive hω f t
  have h₁ : ω (twist (tilt t f) t) ≠ 0 := by
    intro h
    rw [moment,he,map_smul,smul_eq_mul,h,mul_zero] at hp
    exact (lt_irrefl _ hp)
  have hh := H _ (tilt_bound ht hf) t ht hl h₁ i
  rw [← div_le_iff₀ hp,← abs_of_pos hp,← abs_div]
  simpa only [moment,he,mul_smul_comm,map_smul,smul_eq_mul,mul_div_mul_left _ _ hc.ne',read]
    using hh

theorem Mild.slope (H : Mild ω g p) (hω : State ω) (hf : ∀ i, |f i| ≤ 1)
    (ht : 0 < t) (hl : t ≤ 2^23*g) :
    ω (M f * weight f t) ≤ (p/2)*t*(Fintype.card V:ℝ)*moment ω f t := by
  rw [M,Finset.sum_mul,map_sum]
  refine (sum_le_sum (g:=fun _ => (p/2)*t*moment ω f t) fun i _ => ?_).trans_eq ?_
  · rw [smul_mul_assoc,map_smul,smul_eq_mul]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans (H.site hω hf ht hl i)
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

end Impulse

end Reduction

end Kondo
