module

public import Kondo.LiebMajorant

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

variable (L : Levels (H o J g u))

def Bound (d : ℝ) := ∀ t, 0 ≤ t → ∀ p X, Local o p X → Both L t p X o (growth d t)

theorem initial (h : Grid o J g u) : Bound L (16*Fintype.card V) := by
  intro t ht p X hx
  obtain ⟨hr,hi⟩ := wave_cap L t hx.2.1
  have hh (Y : Op V) (hy : Cap Y (2*2)) : Ripple o p Y (growth (16*Fintype.card V) t) := by
    refine (rough h.inj hx.1 hy univ (by simp)).mono ?_
    rw [card_univ,growth]
    exact le_trans (le_of_eq (by ring))
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  exact ⟨hh _ hr,hh _ hi⟩

theorem rate (h : Grid o J g u) (hd : 0 ≤ d) (hB : Bound L d) (ht : 0 ≤ t) (hx : Local o p X) :
    Both L t p (comm (H o J g u) X) o (512*growth d t) := by
  have hm (Y : Op V) (hy : Local o 1 Y) :=
    Both.comm (hB t ht 1 Y hy) (hB t ht p X hx) hx.1 hy.2.1 hx.2.1
  have hg := growth_pos hd t
  constructor
  · intro φ q hq hf
    refine (h.cost_bound hx (φ := (detect o p φ).comp (waveRe L t))
      (by positivity : 0 ≤ 32*growth d t*q) (fun Y hy => (hm Y hy).1 _ _ hq hf)).trans ?_
    nlinarith
  intro φ q hq hf
  refine (h.cost_bound hx (φ := (detect o p φ).comp (waveIm L t))
    (by positivity : 0 ≤ 32*growth d t*q) (fun Y hy => (hm Y hy).2 _ _ hq hf)).trans ?_
  nlinarith

theorem improve (h : Grid o J g u) (hd : 0 ≤ d) (hB : Bound L d) : Bound L (16+d/2) := by
  intro t ht p X hx
  have hh := Local.initial h.inj hx
  obtain ⟨hr,hi⟩ := start L X
  constructor
  · intro φ q hq hf
    refine growth_bound hq hd (fun r => re_rate L (detect o p φ) X r)
      (by rw [hr]; exact hh φ q hq hf) (fun r hr' => ?_) ht
    rw [abs_neg]
    exact (rate L h hd hB hr' hx).2 φ q hq hf
  intro φ q hq hf
  refine growth_bound hq hd (fun r => im_rate L (detect o p φ) X r)
    (by rw [hi,map_zero,abs_zero]; positivity)
    (fun r hr' => (rate L h hd hB hr' hx).1 φ q hq hf) ht

theorem iterate (h : Grid o J g u) (n : ℕ) :
    Bound L (32 + (1/2)^n * (16*Fintype.card V)) := by
  induction n with
  | zero =>
    intro t ht p X hx
    have he : growth (16*Fintype.card V) t ≤ growth (32 + (1/2)^0 * (16*Fintype.card V)) t := by
      unfold growth
      gcongr
      linarith
    have hm := initial L h t ht p X hx
    exact ⟨hm.1.mono he,hm.2.mono he⟩
  | succ n ih =>
    convert improve L h (by positivity) ih using 1
    rw [pow_succ]
    ring

theorem forward (h : Grid o J g u) : Bound L 32 := by
  intro t ht p X hx
  have hc : Tendsto (fun n : ℕ => 32 + (1/2:ℝ)^n * (16*Fintype.card V)) atTop (𝓝 32) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (16*(Fintype.card V:ℝ))).const_add 32)
  constructor
  · intro φ q hq hf
    exact ge_of_tendsto' ((hc.mul_const (Real.exp (1024*t))).mul_const q)
      fun n => (iterate L h n t ht p X hx).1 φ q hq hf
  intro φ q hq hf
  exact ge_of_tendsto' ((hc.mul_const (Real.exp (1024*t))).mul_const q)
    fun n => (iterate L h n t ht p X hx).2 φ q hq hf

/-- A volume-independent bound on all graded commutators tested simultaneously. -/
theorem propagate (h : Grid o J g u) (t : ℝ) (hx : Local o p X) :
    Both L t p X o (growth 32 |t|) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact forward L h t ht p X hx
  have hp := forward L h (-t) (neg_nonneg.mpr ht) p X hx
  obtain ⟨hr,hi⟩ := reverse L t X
  rw [abs_of_nonpos ht]
  unfold Both at hp
  rw [hr,hi] at hp
  refine ⟨hp.1,fun φ q hq hf => ?_⟩
  simpa only [map_neg,abs_neg] using hp.2 φ q hq hf

end Lieb

end Kondo
