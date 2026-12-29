module

public import Kondo.SurgeQuota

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

theorem scalar {v w C b n : ℝ} (hc : 1 ≤ C) (hb : 0 ≤ b) (hn : 1 ≤ n)
    (hw : 0 ≤ w) (h1 : v^2 ≤ w^2+C*n*b^2)
    (h2 : w^2 ≤ C*n*b^2 + C*w + C*(v+C*b)) :
    w ≤ C*(Real.sqrt n*b+2) := by
  have hc' : 0 ≤ C := by linarith
  have hn' : 0 ≤ n := by linarith
  let r := Real.sqrt n * b
  have hr : b ≤ r := le_mul_of_one_le_left hb (Real.one_le_sqrt.mpr hn)
  have hr' : 0 ≤ r := hb.trans hr
  have he : C*n*b^2 ≤ (C*r)^2 := by
    unfold r
    rw [mul_pow,mul_pow,Real.sq_sqrt hn',← mul_assoc (C^2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hc (by decide : 2 ≠ 0)) hn') (sq_nonneg b)
  have hv : v ≤ w + C*r := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_nonneg hw (mul_nonneg hc' hr')]
  have hf : w-C ≤ C*(r+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h2,he,mul_le_mul_of_nonneg_left hv hc',
      mul_le_mul_of_nonneg_left hr (sq_nonneg C)]
  change w ≤ C*(r+2)
  linarith

variable {L : Levels (H o J g u)}

theorem leg_bound (h : Grid o J g u) (hw : State ω) (i : V × Bool) :
    let S := witness L o T
    rms ω (S * leg o i * D) ≤ rms ω (S*D) + price T * rms ω D := by
  intro S
  have he : S * leg o i * D = leg o i * (S*D) + comm S (leg o i) * D := by
    rw [comm,Matrix.sub_mul,← Matrix.mul_assoc]
    abel
  rw [he]
  exact (rms_add hw _ _).trans (add_le_add
    ((rms_mul hw (unit_leg h.inj i) _).trans_eq (one_mul _))
    (rms_mul hw (comm_leg h i) _))

theorem norm [Nonempty V] (h : Grid o J g u) (hd : Profile L o D)
    (hw : State (gibbs (H o J g u) T false)) :
    let S := witness L o T
    let Ω := gibbs (H o J g u) T false
    rms Ω (Sᵀ*D) ≤ price T * (Real.sqrt (Fintype.card V) * rms Ω D + 2) := by
  intro S Ω
  have hn : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hp := price_pos T
  have hr := rms_nn Ω D
  have hx := rms_nn Ω (S*D)
  have hy := rms_nn Ω (Sᵀ*D)
  refine scalar (major T).1 hr hn hy (reverse_cost h hd hw) ?_
  have he : rms Ω (Sᵀ*D)^2 = Ω (D*S*(Sᵀ*D)) := by
    rw [rms_sq hw,transpose_mul,transpose_transpose,hd.symm]
  rw [he]
  have hh := adjoint_cost h hd hw
  have h1 := (le_abs_self _).trans (left_bound (E := Sᵀ) h.inj hd hw)
  have h2 := (le_abs_self _).trans (right_bound (E := Sᵀ) hd hw
    (by positivity : 0 ≤ rms Ω (S*D) + price T * rms Ω D)
    (by rw [transpose_transpose]; exact fun i => leg_bound h hw i))
  rw [split L T D Sᵀ o]
  exact add_le_add (add_le_add hh (h1.trans (mul_le_mul_of_nonneg_right
    (major T).2.1 hy))) (h2.trans (mul_le_mul_of_nonneg_right (major T).2.1 (by positivity)))

end Surge

end Kondo
