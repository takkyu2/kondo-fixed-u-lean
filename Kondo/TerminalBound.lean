module

public import Kondo.TerminalFlux

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Noise

variable {I D : Type} {C : I → I → ℝ} {G : List I → ℝ}
  {r b m t : ℝ}

theorem asym_step (h : Gaussian (asym C) b) (hs : Skew G) (h₀ : |G []| ≤ m)
    (he : ∀ x, Test (asym C) b r (m*r) (Wick.remainder C G x)) :
    Test (asym C) b r m G := by
  intro J p a K hk W
  apply close_step _ h₀ (h (hk.flow (t := 0) ⟨le_rfl,zero_le_one⟩).drop W)
  have hd (t : ℝ) :
      HasDerivAt (fun z => m*price b (z*r) a W) (m*(Noise.rate b (t*r) a W*r)) t := by
    have hh : HasDerivAt (fun z => z*r) r t := by simpa using (hasDerivAt_id' t).mul_const r
    exact ((price_deriv b a W (t*r)).comp t hh).const_mul m
  have hh := variation (trace_deriv p a K (asym_skew C) hs W) hd
  have hv (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |flux p a (fun i => t*a i) (path p a K (asym C) t) (asym C) G W| ≤
        m*(Noise.rate b (t*r) a W*r) := by
    rw [flux_asym,show m*(Noise.rate b (t*r) a W*r) = m*r*Noise.rate b (t*r) a W by ring]
    apply pick_bound
    intro i w _
    rw [abs_mul,abs_of_nonneg (hk.1 i),← price_scale]
    exact (mul_le_mul_of_nonneg_left (he (p i) (hk.flow ht) w) (hk.1 i)).trans_eq (by ring)
  have hz := hh hv
  simp only [path_one,one_mul,zero_mul,mix_pure,price,add_zero,weight_const] at hz
  rw [mul_sub]
  exact hz

variable [Fintype I] [Fintype D] {U : D → List I → ℝ}

theorem system_improve (k : Wick.System C U b r)
    (h : Gaussian (asym C) b) (hs : ∀ q, Skew (U q)) (hb : 0 ≤ b) (hr : 0 < r)
    (h₀ : ∀ q, |U q []| ≤ 1) (ht : 0 ≤ t)
    (hu : ∀ q, Test (asym C) b r (1+t) (U q)) (q : D) :
    Test (asym C) b r (1+t/2) (U q) := by
  apply asym_step h (hs q) ((h₀ _).trans (le_add_of_nonneg_right (by positivity)))
  intro x
  have he : Wick.remainder C (U q) x =
      ∑ i, k.k q x i • (fun Y => U i.1 (i.2.val++Y)) := by
    funext W
    simp only [Wick.remainder,k.law q x W,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      add_sub_cancel_left]
  rw [he]
  refine Test.mono hb hr.le (test_sum _ (fun i _ => Test.smul (k.k q x i)
    ((hu i.1).prefix i.2.val))) ?_
  simp_rw [mul_left_comm (|k.k q x _|) (1+t),← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (k.cost q x) (by positivity : 0 ≤ 1+t),hr,mul_nonneg ht hr.le]

end Reduction

end Kondo
