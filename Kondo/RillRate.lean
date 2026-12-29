module

public import Kondo.RillStep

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

open MeasureTheory Kondo.Gas

variable {f : ℝ → ℝ} {G : (k : ℕ) → Fin k → ℝ}
  {a b c ε δ T t dt : ℝ} {n : ℕ} {k : Fin n}

def edgeFee (n : ℕ) (a : ℝ) (k : Fin n) := if k ∈ curtain n 2 then a else 0

theorem edgeFee_pos (ha : 0 ≤ a) (k : Fin n) : 0 ≤ edgeFee n a k := by
  unfold edgeFee;split <;> first | assumption | rfl

theorem edgeFee_bound (n : ℕ) (ha : 0 ≤ a) :
    (∑ k, edgeFee n a k) ≤ 2*a := by
  unfold edgeFee
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
  have hh : univ.filter (fun k => k ∈ curtain n 2) = (curtain n 2).toFinset := by
    ext;simp
  rw [hh]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast curtain_card n 2) ha

theorem total_cost {s : Fin n → ℝ} (hf : Continuous f) (hd : 0 < dt)
    (he : (n:ℝ)*dt = b) (ha : 0 ≤ a)
    (h : ∀ k : Fin n, |dt * s k - tileInt f dt k.val| ≤ dt*(ε+edgeFee n a k)) :
    |dt * ∑ k, s k - ∫ t in (0:ℝ)..b, f t| ≤ b*ε + dt*(2*a) := by
  rw [Finset.mul_sum,← tile_sum hf he,← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => h k).trans ?_)
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_add,← mul_assoc,mul_comm dt (n:ℝ),he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (edgeFee_bound n ha) hd.le)

end Chrono

end Reduction

end Kondo
