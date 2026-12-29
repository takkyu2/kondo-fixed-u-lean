module

public import Kondo.SurgeErrors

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

def price (T : ℝ) := 128 * margin T^3

theorem major (T : ℝ) : 1 ≤ price T ∧ margin T*32 ≤ price T ∧
    4*margin T*32 ≤ price T := by
  have hm := (margin_bounds T).1
  have hr : 1 ≤ margin T^2 := one_le_pow₀ (by linarith)
  have hh := le_mul_of_one_le_right (margin_pos T).le hr
  unfold price
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

theorem price_pos (T : ℝ) : 0 < price T := zero_lt_one.trans_le (major T).1

variable {L : Levels (H o J g u)}

theorem comm_leg (h : Grid o J g u) (i : V × Bool) :
    Cap (comm (witness L o T) (leg o i)) (price T) := by
  have hh := local_comm L h.inj (by norm_num : |(-1:ℝ)| = 1)
    (fast_local L h (local_leg h.inj i)) (fast_local L h (trans_leg h.inj i)) T
  rw [comm_swap]
  simpa using (hh.scale (-1)).mono (b := price T) (by simpa using (major T).2.2)

theorem adjoint_cost (h : Grid o J g u) (hd : Profile L o D)
    (hw : State (gibbs (H o J g u) T false)) :
    let S := witness L o T
    let Ω := gibbs (H o J g u) T false
    main L T D Sᵀ o ≤ price T * Fintype.card V * rms Ω D^2 := by
  intro S Ω
  have hx : Fast L o 1 Sᵀ (32 * margin T^2 * Fintype.card V) :=
    ⟨by positivity,witness_cost L h T⟩
  have hn : 0 ≤ Ω (D*D) := by simpa only [hd.symm] using hw.2.2 D
  have hh := mul_le_mul_of_nonneg_right (hx.cost_fwd T) hn
  rw [Finset.sum_mul] at hh
  rw [rms_sq hw,hd.symm]
  refine le_trans ?_ (hh.trans ?_)
  · refine sum_le_sum fun i _ => (le_abs_self _).trans (sandwich hw hd.symm ?_)
    exact ((Lieb.transpose (unit_leg h.inj i)).mul (costed _)).mono (one_mul _).le
  unfold price
  have hm := margin_pos T
  have hp : 0 ≤ margin T^3 * Fintype.card V * Ω (D*D) := by positivity
  linarith only [hp]

theorem reverse_cost (h : Grid o J g u) (hd : Profile L o D)
    (hw : State (gibbs (H o J g u) T false)) :
    let S := witness L o T
    let Ω := gibbs (H o J g u) T false
    rms Ω (S*D)^2 ≤ rms Ω (Sᵀ*D)^2 + price T * Fintype.card V * rms Ω D^2 := by
  intro S Ω
  have hh := (neg_le_abs _).trans (sandwich hw hd.symm (clash L h T))
  rw [comm,Matrix.mul_sub,Matrix.sub_mul,map_sub] at hh
  rw [rms_sq hw,rms_sq hw,rms_sq hw,transpose_mul,transpose_mul,transpose_transpose,hd.symm]
  simp only [Matrix.mul_assoc] at hh ⊢
  unfold price S
  linarith only [hh]

end Surge

end Kondo
