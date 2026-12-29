module

public import Kondo.RetreatBase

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

variable {I M L : Type} {F R D K U C H : I → I → ℝ}
  {B : L → L → ℝ} {T : I → L} {W : Weight I M} {X Y : List I}
  {m : List M} {P Q V : I → Poly I M} {A Z : Poly I M}
  {dt s t q δ g u a b : ℝ} {G : List M → List I → ℝ}

variable {p : ℝ} {k : Key I M}

theorem Safe.empty (h : Safe q (descend s) b (terminalPrice (descend s)) G)
    (hq : 0 < q) (hs : 0 < s) (hb : 0 ≤ b) (hu : 16 ≤ q*s)
    (hz : |G [] []| ≤ b*ratio q s)
    (hk : sector 0 k) :
    |insertions G id [] [] k| ≤ b*ratio q s * unitCost (q*s) (lowPrice s) k := by
  rcases k with ⟨m,X⟩
  simp only [insertions,List.map_id,List.append_nil,unitCost]
  have hy := ratio_pos hq hs
  have ht := term_pos (descend_pos hs)
  by_cases hm : m = []
  · subst m
    rw [List.length_nil,pow_zero,one_mul]
    by_cases hx : X = []
    · simpa only [hx,List.length_nil,pow_zero,mul_one] using hz
    have hh := h.2 X hk
    rw [ratio_step hq hs] at hh
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (rate_shrink hs
      (List.length_pos_of_ne_nil hx)) (mul_nonneg hb hy.le)))
    exact le_of_eq (by ring)
  refine (h.1 m X hk).trans ?_
  rw [mul_assoc,mul_assoc b,← mul_assoc (ratio q s)]
  refine mul_le_mul_of_nonneg_left ?_ hb
  exact mul_le_mul (rate_mark hq hs hu (List.length_pos_of_ne_nil hm))
    (pow_le_pow_left₀ ht.le (term_next hs) _) (pow_nonneg ht.le _)
    (mul_nonneg hy.le (pow_nonneg (mul_pos hq hs).le _))

end Chrono

end Reduction

end Kondo
