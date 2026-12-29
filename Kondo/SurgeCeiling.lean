module

public import Kondo.SurgeNorm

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

variable {L : Levels (H o J g u)}

theorem gate_right (ho : Function.Injective o) (hw : State ω) (D : Op V) (i : V × Bool) :
    rms ω ((Pinch.gate V)ᵀ * leg o i * D) ≤ rms ω D :=
  (rms_mul hw ((Lieb.transpose (Pinch.closed V)).mul (unit_leg ho i)) D).trans_eq (by ring)

theorem cap_main [Nonempty V] (h : Grid o J g u) (hd : Profile L o D)
    (hw : State (gibbs (H o J g u) T false)) :
    let Ω := gibbs (H o J g u) T false
    let b := rms Ω D
    main L T D (Pinch.gate V) o ≤ price T * (Real.sqrt (Fintype.card V)*b^2 + 4*b) := by
  intro Ω b
  let S := witness L o T
  have hb : 0 ≤ b := rms_nn _ _
  have h1 : rms Ω (Pinch.gate V * D) ≤ b := (rms_mul hw (Pinch.closed V) _).trans_eq (one_mul _)
  have hx : Ω (D * S * (Pinch.gate V * D)) ≤
      price T * (Real.sqrt (Fintype.card V)*b+2) * b := by
    have hh := (le_abs_self _).trans (pairing hw (D*S) (Pinch.gate V*D))
    rw [transpose_mul,hd.symm] at hh
    exact hh.trans (mul_le_mul (norm h hd hw) h1 (rms_nn _ _)
      (le_trans (rms_nn _ _) (norm h hd hw)))
  have hl := (neg_le_abs _).trans (left_bound (E := Pinch.gate V) h.inj hd hw)
  have hr := (neg_le_abs _).trans (right_bound hd hw hb (gate_right h.inj hw D))
  have hl' := hl.trans (mul_le_mul (major T).2.1 h1 (rms_nn _ _) (price_pos T).le)
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (major T).2.1 hb)
  unfold S Ω at hx
  rw [split] at hx
  linarith only [hx,hl',hr']

end Surge

end Kondo
