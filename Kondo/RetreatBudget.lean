module

public import Kondo.RetreatAtom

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

variable {I M L : Type} [Fintype I] [Fintype M] {F R D K U C H : I → I → ℝ}
  {B : L → L → ℝ} {T : I → L} {W : Weight I M} {X Y : List I}
  {m : List M} {P Q V : I → Poly I M} {A Z : Poly I M}
  {dt s t q δ g u a b : ℝ} {G : List M → List I → ℝ}

theorem rate_next (hs : 0 < s) :
    2^16 * terminalPrice (descend s) ≤ lowPrice s := by
  rw [terminalPrice,descend_amp hs,lowPrice]
  linarith only [amp_pos hs]

theorem term_next (hs : 0 < s) : terminalPrice (descend s) ≤ lowPrice s :=
  (le_mul_of_one_le_left (term_pos (descend_pos hs)).le
    (show 1 ≤ (2:ℝ)^16 by norm_num)).trans (rate_next hs)

theorem rate_shrink (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    2^16 * terminalPrice (descend s) ^ n ≤ lowPrice s ^ n := by
  have ht := term_pos (descend_pos hs)
  rcases n with _ | k
  · contradiction
  rw [pow_succ' _ k,pow_succ' _ k,← mul_assoc]
  exact mul_le_mul (rate_next hs) (pow_le_pow_left₀ ht.le (term_next hs) _)
    (pow_nonneg ht.le _) (ht.le.trans (term_next hs))

theorem rate_mark (hq : 0 < q) (hs : 0 < s) (hu : 16 ≤ q*s) {n : ℕ} (hn : 0 < n) :
    2^n ≤ ratio q s * (q*s)^n := by
  rcases n with _ | k
  · contradiction
  rw [pow_succ',pow_succ',← mul_assoc,ratio,div_mul_cancel₀ _ (mul_pos hq hs).ne']
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    (by positivity) (by norm_num)

end Chrono

end Reduction

end Kondo
