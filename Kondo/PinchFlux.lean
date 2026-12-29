module

public import Kondo.PinchLegs

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pinch

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P : Op V} {g u T a b t : ℝ} {ω : Probe V}

variable {L : Levels (H o J g u)}

theorem LegBound.pair (hx : LegBound o L T X) (hy : LegBound o L T Y) (t : ℝ) :
    Both L t 1 (X*Y) o (8 * margin T^2 * Real.exp (1024* |t|)) := by
  have ha := hx.2 t
  have hb := hy.2 t
  obtain ⟨hr,hi⟩ := wave_cap L t hx.1
  obtain ⟨hs,hj⟩ := wave_cap L t hy.1
  have hh : |(-1:ℝ)| = 1 := by norm_num
  rw [show (1:ℝ) = (-1)*(-1) by norm_num]
  unfold Both
  rw [re_mul,im_mul]
  exact ⟨((ha.1.product hb.1 hh hr hs).sub (ha.2.product hb.2 hh hi hj)).mono
      (le_of_eq (by ring)),
    ((ha.2.product hb.1 hh hi hs).add (ha.1.product hb.2 hh hr hj)).mono
      (le_of_eq (by ring))⟩

theorem point_cost (L : Levels (H o J g u)) (h : Grid o J g u) (T : ℝ) (i : V × Bool) (t : ℝ) :
    Both L t 1 (point L T (leg o i))ᵀ o (16 * margin T^2 * Real.exp (1024* |t|)) := by
  have hx := single L h T i
  have hy : LegBound o L T (blur L 0 (leg o i))ᵀ := by
    simpa only [one_smul] using raised L h T i 0 1 zero_le_one
      (by simpa only [one_mul] using (margin_bounds T).2.1)
  have hz : LegBound o L T (second L T (leg o i))ᵀ := by
    rw [second,transpose_smul]
    exact raised L h T i _ _ (Real.exp_pos _).le (margin_bounds T).2.2
  have ha := hy.pair hx t
  have hb := hx.pair hz t
  unfold Both
  rw [point,transpose_sub,transpose_mul,transpose_mul,transpose_transpose,map_sub,map_sub]
  exact ⟨(ha.1.sub hb.1).mono (by linarith),(ha.2.sub hb.2).mono (by linarith)⟩

variable (L : Levels (H o J g u))

theorem witness_cost (h : Grid o J g u) (T t : ℝ) :
    Both L t 1 (witness L o T)ᵀ o
      (32 * margin T^2 * Fintype.card V * Real.exp (1024* |t|)) := by
  have ha := fun i (_ : i ∈ (univ : Finset (V × Bool))) => point_cost L h T i t
  have hn : ∑ _ : V × Bool, 16 * margin T^2 * Real.exp (1024* |t|) ≤
      32 * margin T^2 * Fintype.card V * Real.exp (1024* |t|) := by
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  unfold Both
  rw [witness,transpose_sum,map_sum,map_sum]
  exact ⟨(Ripple.sum _ fun i hi => (ha i hi).1).mono hn,
    (Ripple.sum _ fun i hi => (ha i hi).2).mono hn⟩

theorem tested (T : ℝ) (R : Op V) :
    gibbs (H o J g u) T false (witness L o T * R) =
      ∑ i, gibbs (H o J g u) T false ((leg o i)ᵀ * comm (blur L 0 (leg o i)) R) := by
  simp only [witness,Finset.sum_mul,map_sum,point_identity]

theorem fluctuation (h : Grid o J g u) (hw : State (gibbs (H o J g u) T false)) :
    let S := witness L o T
    gibbs (H o J g u) T false (S*Sᵀ) ≤
      Lieb.cost * (32 * margin T^2 * Fintype.card V) := by
  let φ (i : V × Bool) := (gibbs (H o J g u) T false).comp
    (LinearMap.mulLeft ℝ (leg o i)ᵀ)
  have hf (i : V × Bool) : Test (φ i) 1 := by
    intro Y b hy
    exact ((Lieb.transpose (unit_leg h.inj i)).mul hy).mean hw
  have hm := tested_sum L o φ hf (by positivity) (witness_cost L h T)
  dsimp only
  rw [tested]
  have he (i : V × Bool) :
      φ i (comm (witness L o T)ᵀ (blur L 0 (leg o i))) =
        - gibbs (H o J g u) T false
          ((leg o i)ᵀ * comm (blur L 0 (leg o i)) (witness L o T)ᵀ) := by
    rw [comm,← neg_sub]
    simp only [φ,LinearMap.comp_apply,LinearMap.mulLeft_apply,map_neg,comm]
  simp only [he,Finset.sum_neg_distrib,abs_neg] at hm
  exact le_trans (le_abs_self _) hm

end Pinch

end Kondo
