module

public import Kondo.SurgeTransfer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

/-- Uniform-in-volume control of the real-time graded commutator sums. -/
def Fast (L : Levels A) (o : V → ℕ) (p : ℝ) (Y : Op V) (a : ℝ) :=
  0 ≤ a ∧ ∀ t, Both L t p Y o (a * Real.exp (1024* |t|))

variable {L : Levels A}

theorem Fast.bare (h : Fast L o p Y a) {φ : Family V} (hq : 0 ≤ q)
    (hf : ∀ i, Test (φ i) q) :
    |∑ i, φ i (bracket p Y (leg o i))| ≤ a*q := by
  simpa only [detect_eq,(start L Y).1,abs_zero,mul_zero,Real.exp_zero,mul_one] using
    (h.2 0).1 _ _ hq hf

def applyTo (Y : Op V) (p : ℝ) (φ : Probe V) :=
  φ.comp (LinearMap.mulLeft ℝ Y - p • LinearMap.mulRight ℝ Y)

theorem applyTo_eq (Y : Op V) (p : ℝ) (φ : Probe V) (X : Op V) :
    applyTo Y p φ X = φ (bracket p Y X) := rfl

theorem Fast.smooth (h : Fast L o p Y a) {φ : Family V} (hq : 0 ≤ q)
    (hf : ∀ i, Test (φ i) q) (r : ℝ) :
    |∑ i, φ i (bracket p Y (blur L r (leg o i)))| ≤ Lieb.cost * (a*q) := by
  let F (i : V × Bool) := applyTo Y p (φ i)
  apply many L F (leg o) r (mul_nonneg h.1 hq)
  intro t
  let R (i : V × Bool) := (φ i).comp (waveRe L t)
  let I (i : V × Bool) := (φ i).comp (waveIm L t)
  have hr : ∀ i, Test (R i) (2*q) := fun i =>
    pass (hf i) (fun hx => (wave_cap L t hx).1)
  have hi : ∀ i, Test (I i) (2*q) := fun i =>
    pass (hf i) (fun hx => (wave_cap L t hx).2)
  have he : ∑ i, F i (waveRe L t (leg o i)) =
      detect o p R (waveRe L t Y) + detect o p I (waveIm L t Y) := by
    rw [detect_eq,detect_eq,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change φ i (bracket _ _ _) = _
    rw [transfer_re,map_add]
    rfl
  have hk : ∑ i, F i (waveIm L t (leg o i)) =
      detect o p I (waveRe L t Y) - detect o p R (waveIm L t Y) := by
    rw [detect_eq,detect_eq,← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    change φ i (bracket _ _ _) = _
    rw [transfer_im,map_sub]
    rfl
  have hq' : 0 ≤ 2*q := by positivity
  have hh : a * Real.exp (1024* |t|) * (2*q) + a * Real.exp (1024* |t|) * (2*q) ≤
      growth 32 |t| * (a*q) := by
    unfold growth
    nlinarith only [mul_nonneg (mul_nonneg h.1 hq) (Real.exp_pos (1024* |t|)).le]
  have h1 := (abs_add_le _ _).trans ((add_le_add ((h.2 t).1 R _ hq' hr)
    ((h.2 t).2 I _ hq' hi)).trans hh)
  have h2 := (abs_sub _ _).trans ((add_le_add ((h.2 t).1 I _ hq' hi)
    ((h.2 t).2 R _ hq' hr)).trans hh)
  simp only [wave_eq,map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,he,hk]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h1)
    ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans h2)).trans_eq
    (by unfold growth; ring)

end Surge

end Kondo
