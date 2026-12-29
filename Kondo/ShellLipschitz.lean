module

public import Kondo.ShellResponse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D H C A B Z : Matrix I I ℝ}
  {s t dt β a b : ℝ}

structure Close (D H C Z : Matrix I I ℝ) (dt : ℝ) : Prop extends Ready D H C dt where
  sourceZ : schur (comm Z ((D+H)*C)) ≤ 1
  remainderZ : schur (comm Z (dt • (D*C))) ≤ 1

theorem deriv_pair {u v : ℝ} (ha : schur A ≤ a) (hb : schur B ≤ b)
    (h₁ : schur (comm Z A) ≤ u) (h₂ : schur (comm Z B) ≤ v) :
    schur (comm Z (A*B)) ≤ u*b+a*v := by
  rw [comm_right]
  exact schur_plus (schur_prod h₁ hb) (schur_prod ha h₂)

theorem Local.deriv_bulk [Nonempty I] (l : Local Ω D H Z dt β)
    (h : Close D H C Z dt) (hs : 0 < s) (hl : s ≤ 1) :
    schur (comm Z (C - cut Ω s * C)) ≤ 33000/s^3 := by
  have he : C - cut Ω s * C = green Ω s * (Ω*C) := by
    rw [cut,smul_mul_assoc,sub_eq_iff_eq_add]
    exact l.expand _ hs
  rw [he,l.identity C,mul_add,← mul_assoc,← mul_assoc (green Ω s) Dᵀ,mul_add,deriv_add]
  have hx := schur_plus (l.deriv_time hs hl) (l.deriv_space hs hl)
  rw [← deriv_add] at hx
  refine (schur_plus
    (deriv_pair (schur_plus (l.temp hs) (l.space hs)) h.source hx h.sourceZ)
    (deriv_pair (l.temp hs) (schur_prod l.hop h.remainder) (l.deriv_time hs hl)
      (deriv_pair l.hop h.remainder l.lipH h.remainderZ))).trans ?_
  field_simp
  nlinarith only [pow_le_pow_left₀ hs.le hl 2]

theorem Local.bulk_half [Nonempty I] (l : Local Ω D H Z dt β)
    (h : Close D H C Z dt) (hd : 0 < dt) (hd' : dt ≤ 1) (hs : 0 < s) (hl : s ≤ 1) :
    let A := halfShift dt C - cut Ω s * halfShift dt C
    schur A ≤ 169/s ∧ schur (comm Z A) ≤ 34000/s^3 := by
  have he : C - cut Ω s * C = green Ω s * (Ω*C) := by
    rw [cut,smul_mul_assoc,sub_eq_iff_eq_add]
    exact l.expand _ hs
  have hv : halfShift dt C - cut Ω s * halfShift dt C =
      (C-cut Ω s * C) + (dt/2) • (1-cut Ω s) := by
    rw [half_product,halfShift,smul_sub];abel
  dsimp only
  rw [hv]
  constructor
  · rw [he]
    refine (schur_plus (l.bulk h.toReady hs) (le_refl _)).trans ?_
    rw [schur_scale,abs_of_pos (by positivity : 0 < dt/2)]
    have hh := (schur_sub (1 : Matrix I I ℝ) (cut Ω s)).trans
      (add_le_add schur_one.le (l.cut_le hs))
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity))).trans ?_
    field_simp
    nlinarith only [mul_le_mul hd' hl hs.le zero_le_one]
  rw [deriv_add,deriv_scale]
  refine (schur_plus (l.deriv_bulk h hs hl) (le_refl _)).trans ?_
  have hm : comm Z (1-cut Ω s) = -comm Z (cut Ω s) := by
    simp only [comm,mul_sub,sub_mul,mul_one,one_mul];abel
  rw [schur_scale,hm,abs_of_pos (by positivity : 0 < dt/2),
    show ∀ A : Matrix I I ℝ, schur (-A) = schur A from fun _ => by simp [schur]]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (l.deriv_cut hs)
    (by positivity))).trans ?_
  field_simp
  linarith only [mul_le_mul hd' (pow_le_pow_left₀ hs.le hl 2) (sq_nonneg _) zero_le_one]

end Mesh

end Kondo
