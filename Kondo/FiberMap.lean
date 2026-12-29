module

public import Kondo.FiberMinor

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {n m r k : ℕ}
  {s t b a dt T q δ g u : ℝ} {R D A : StrandMat V n}
  {W : List (Strand V n)} {l : Pick V n} (z : Lab V)

def Lab.stock := z.fee * inflation V z.T 22

theorem Lab.cutoff : ∃ r : ℕ, z.stock ≤ z.mass * 2^r := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (z.stock / z.mass) (show (1:ℝ)<2 by norm_num)
  exact ⟨r,by rw [mul_comm]; exact ((div_lt_iff₀ z.mass_pos).mp hr).le⟩

def Lab.ready (t : ℝ) (r n : ℕ) :=
  0 < n ∧ MildRow (z.dt n) z.g z.u 22 ∧ MildRow (z.dt n) z.g z.u 4 ∧
    z.stock ≤ z.mass * 2^r ∧
    z.small r n (damp V (z.dt n)) ≤ z.mass * (amp t)^r

theorem Lab.plenty (ht : 0 < t) : ∃ r, ∀ᶠ n in atTop, z.ready t r n := by
  obtain ⟨r,hr⟩ := z.cutoff
  refine ⟨r,?_⟩
  have hp := mul_pos z.mass_pos (pow_pos (amp_pos ht) r)
  filter_upwards [eventually_gt_atTop 0,z.mild (show (1:ℝ) ≤ 22 by norm_num),
    z.mild (show (1:ℝ) ≤ 4 by norm_num),
    (z.small_limit r z.damp_limit).eventually (gt_mem_nhds hp)] with n hn hm hq hs
  exact ⟨hn,hm,hq,hr,le_of_lt hs⟩

end Chrono

end Reduction

end Kondo
