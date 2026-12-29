module

public import Kondo.PauliShrink

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I M : Type} {a : Dir} {d e : Bool} {x : X} {g u dt s q δ r : ℝ}
  {C U H : I → I → ℝ} {V P Q : I → Poly I M} {A B L : Poly I M} {k : Key I M}
  {F : Warp I M} {l : List (Token X)}

theorem spent_one (hp : 0 < r) (hq : 16 ≤ q) (k : Key I M) :
    spentCost k ≤ 16/q * unitCost q r k := by
  have hq' : 0 < q := by linarith
  unfold spentCost unitCost
  split
  · rename_i hk
    rw [hk.1,List.length_nil,pow_zero,mul_one]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (List.length_pos_iff.mpr hk.2))
    rw [hm,pow_succ,pow_succ,mul_comm (q^m),← mul_assoc,div_mul_cancel₀ _ hq'.ne']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq _) (by norm_num)).trans_eq
      (mul_comm _ _)
  positivity

theorem pair_grow (hq : 0 < q) (hs : 0 < s) (hu : s ≤ 1) (hc : 16 ≤ q*s)
    (hb : budgetF A (unitCost (q*s) (lowPrice s)) ≤ 2^17*s*amp s) :
    budgetF A spentCost ≤ 2^22/q*(s-descend s) := by
  have hp : 0 < lowPrice s := mul_pos (by norm_num) (amp_pos hs)
  refine (budgetF_mono A (fun k _ => spent_one hp hc k)).trans ?_
  rw [budgetF_mul]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 16/(q*s))).trans ?_
  unfold descend
  have he : amp s ≤ s := by
    unfold amp
    apply mul_le_of_le_one_right hs.le
    simpa using Real.sqrt_le_sqrt hu
  field_simp
  linarith

end Reduction

end Kondo
