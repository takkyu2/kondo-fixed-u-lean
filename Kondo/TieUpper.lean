module

public import Kondo.TieGibbs
public import Kondo.BridgeWindow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub Kondo.DOS

namespace Tied

variable {g u T h σ τ : ℝ}

open Tiling

theorem linear_response (d : FixedRange g u) (ht : 0 < T)
    (hc : GridWarm g T)
    (hh : 0 < h) (hhg : h ≤ g^3) (m : ℕ) :
    moment g u T h m ≤ 2*h/g^3 := by
  have he : ∀ j : Cube m, |cubeColor j| ≤ 1 := fun j => unit_abs ((cube_bip m).1 j)
  have hs := total_response cube_symm
    (grid_estimate d hc (ordering_injective _) ht he hh hhg) he
  have hz := moment_zero g u T m
  unfold moment magnetic at hz ⊢
  exact scaled_le hz (Cubic.volume m) hs

theorem quadratic_response (d : FixedRange g u) (ht : 0 < T)
    (hc : GridWarm g T)
    (hh : 0 < h) (hhg : h ≤ g^3) :
    (freeBulk g u T 0-freeBulk g u T h)/h ≤ 2*h/g^3 := by
  rw [bulk_eq d.pos.le d.nn ht,bulk_eq d.pos.le d.nn ht,div_le_iff₀ hh]
  apply le_of_tendsto ((limit_law ht g u 0).sub (limit_law ht g u h))
  filter_upwards with m
  have hs := compare_field ht g u 0 h m
  rw [sub_zero] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left
    (linear_response d ht hc hh hhg m) hh.le]

theorem no_order (d : FixedRange g u) (ht : 0 < T)
    (hc : GridWarm g T) :
    cubeMagnetization g u T = 0 := by
  refine le_antisymm ?_ (interval d.pos.le d.nn ht).1
  have hz : Tendsto (fun h : ℝ => 2*h/g^3) (𝓝[>] 0) (𝓝 0) := by
    have e : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((e.const_mul 2).div_const (g^3))
  apply le_of_tendsto_of_tendsto (derivative d.pos.le d.nn ht) hz
  have hg := d.pos
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < g^3 by positivity))] with h hh he
  exact quadratic_response d ht hc hh (le_of_lt he)

set_option exponentiation.threshold 650 in
theorem upper (d : FixedRange g u) (ht : 2^59*g^2 ≤ T) :
    cubeMagnetization g u T = 0 := by
  have hg := d.pos
  by_cases hs : g ≤ 1/2^128
  · exact no_order d (lt_of_lt_of_le (by positivity) ht) (Or.inl ⟨hs,ht⟩)
  have hb : 8*u ≤ g := by linarith only [hs,d.hubbard]
  exact ((cube_hubbard_window u d.nn (d.hubbard.trans (by norm_num))).2 g
    ⟨hg,d.weak.trans (by norm_num)⟩ hb).2.1 T
    ((mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg g)).trans ht)

end Tied

end Reduction

end Kondo
