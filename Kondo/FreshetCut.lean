module

public import Kondo.FreshetPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

theorem tail_young (ht : 0 < T) (h : mid T ≤ t) (hs : |s| ≤ 1) :
    |r*q*s| ≤ T*(t*r^2 + t*q^2) := by
  have hh : 1 ≤ 2*T*t := by
    unfold mid at h;field_simp at h;linarith only [h]
  have hn := (mid_pos ht).le.trans h
  exact (weighted_young (by positivity : 0 ≤ 2*T) hn (hs.trans hh)).trans_eq (by ring)

theorem folded_tail (ht : 0 < T) (hb : mid T ≤ b) (hs : ∀ i, |S i| ≤ 1)
    (hu : ∀ i, Continuous (U i)) (hw : ∀ i, Continuous (W i)) :
    |folded b S U W - folded (mid T) S U W| ≤
      T * (power b (fun t => t) U + power b (fun t => t) W) := by
  have hc (i : V) : Continuous (fun t => t * U i t ^ 2) := continuous_id'.mul ((hu i).pow 2)
  have hd (i : V) : Continuous (fun t => t * W i t ^ 2) := continuous_id'.mul ((hw i).pow 2)
  unfold power folded
  rw [← strip_add b hc hd,← strip_scale]
  unfold strip
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    tail_abs (mid_pos ht).le hb (((hu i).mul (hw i)).mul continuous_const)
      (continuous_const.mul ((hc i).add (hd i))) ?_ (fun _ hh => tail_young ht hh.1 (hs i)))
  intro t h
  have hn := h.1
  change 0 ≤ T*(t*U i t^2 + t*W i t^2)
  positivity

end Chrono

end Reduction

end Kondo
