module

public import Kondo.DrumPair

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

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

theorem piece_delta (hr : Rates o A B p) (h : Measured ω o j b) (hb : 0 ≤ b)
    (i : V) (hk : k ≤ n) :
    |ω (Slab.piece (A+B) o i n k * atSite j locZ) -
      ω (Slab.piece A o i n k * atSite j locZ)| ≤
        b*512^2*(n*p)*Slab.weight 7 n := by
  simp only [Slab.piece,smul_mul_assoc,sub_mul,map_smul,map_sub,smul_eq_mul]
  rw [← mul_sub,sub_sub_sub_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (pair_delta hr h hb i false hk) (pair_delta hr h hb i true hk)))
    (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by ring)

theorem term_delta (hr : Rates o A B p) (h : Measured ω o j b) (hb : 0 ≤ b)
    (i : V) (n : ℕ) :
    |ω ((Slab.term (A+B) o i n - Slab.term A o i n) * atSite j locZ)| ≤
        b*512^2*(n*p)*7^n := by
  simp only [Slab.term,sub_mul,Finset.sum_mul,map_sub,map_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk =>
    piece_delta hr h hb i (Nat.le_of_lt_succ (mem_range.mp hk))).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Slab.weight]
  push_cast
  field_simp

end Chrono

end Reduction

end Kondo
