module

public import Kondo.SurgeKubo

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

variable {m : ℕ}

set_option exponentiation.threshold 1024

theorem hot (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 < u) (hu' : u ≤ 1/2^131)
    (ht : 0 < T) (hc : 2^59*g^2 ≤ T) (c : Bool) (j : Cube m) :
    row g u T c j ≤ 1024 * factor u T := by
  have h : 3*g/4+u/2 ≤ 1 := by linarith only [hl,hu']
  rw [mul_comm]
  exact (rows hg.le hu h ht c false j).trans (mul_le_mul_of_nonneg_left
    (Bragg.high hg hl hu.le hu' hc j) (zero_le_one.trans (majorant hu ht).1))

theorem lower (hg : 0 < g) (hl : g ≤ 1/2^128) (hu : 0 < u) (hu' : u ≤ 1/2^131)
    (ht : 0 < T) (hc : 2^62*g^2 ≤ T) (c : Bool) (f : Cube m → ℝ) :
    (∑ i, f i^2)/(8*factor u T) ≤ bulk m g u T c (M f*M f) := by
  have h : 3*g/4+u/2 ≤ 1 := by linarith only [hl,hu']
  have hs := (cube_fixed_u_edge g u T hg hl hu.le hu' (by linarith only [hc,sq_nonneg g])).2
    m _ (ordering_injective _) |>.2 f
  have hn : 0 ≤ ∑ i, f i^2 := sum_nonneg fun i _ => sq_nonneg _
  have he : (∑ i, f i^2)/8 ≤ bulk m g u T false (M f*M f) := by
    have hk : 2^59*g^2/T ≤ 1/8 := (div_le_iff₀ ht).mpr (by linarith only [hc])
    unfold bulk
    linarith only [(abs_le.mp hs).1,mul_le_mul_of_nonneg_right hk hn]
  have hp := (majorant hu ht).1
  rw [show (∑ i, f i^2)/(8*factor u T) = (∑ i, f i^2)/8/factor u T by
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring]
  apply (div_le_iff₀' (lt_of_lt_of_le zero_lt_one hp)).mpr
  refine he.trans ?_
  cases c
  · exact le_mul_of_one_le_left (le_trans (by positivity) he) hp
  exact (spin_pair hg.le hu h ht f).1

theorem lower_rate (hg : 0 < g) (hl : g ≤ 1/2^128) (hu : 0 < u) (hu' : u ≤ 1/2^131)
    (ht : 0 < T) (hc : 2^62*g^2 ≤ T) (c : Bool) (f : Cube m → ℝ) :
    (∑ i, f i^2)/(8*factor u T)/(T+2*factor u T*g) ≤ deriv (Kubo.curve g u T c f) 0 := by
  have hp := lt_of_lt_of_le zero_lt_one (majorant hu ht).1
  refine profile_rate hg.le hu.le ht c f (by positivity) (by positivity)
    (lower hg hl hu hu' ht hc c f) (le_of_eq ?_)
  field_simp
  ring

end Surge

end Kondo
