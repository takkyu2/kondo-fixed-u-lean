module

public import Kondo.ArrivalResponse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

set_option exponentiation.threshold 650

variable {g s T q : ℝ}

/-- At a small enough coupling the last shell lies below the point
where the floor in the spin cost is attained. The second alternative
is useful for the quantitative Curie bounds on the larger rectangle. -/
def GridWarm (g T : ℝ) : Prop :=
  (g ≤ 1/2^128 ∧ 2^59*g^2 ≤ T) ∨ 2^82*g^2 ≤ T

theorem GridWarm.floor (ht : GridWarm g T) : 2^59*g^2 ≤ T := by
  rcases ht with h|h
  · exact h.2
  exact (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg g)).trans h

theorem GridWarm.cap (ht : GridWarm g T) (hg : 0 < g) (hs : 0 < s)
    (ha : s ≤ 2^50*g) (hu : s ≤ 1/2^16) (hq : 0 < q) (hx : g*q = 1/2^30) :
    2^24*g*(spinScale q s+2^33*g) ≤ T := by
  rcases ht with ⟨h,hT⟩|hT
  · have he : s ≤ 1/2^76 := by linarith only [h,ha]
    have hb := spinScale_floor hq hx he ha
    linarith only [mul_le_mul_of_nonneg_left hb hg.le,hT,sq_pos_of_pos hg]
  have hb : spinScale q s ≤ 2^46*g := by linarith only [spinScale_cap (q:=q) hs hu,ha]
  linarith only [mul_le_mul_of_nonneg_left hb hg.le,hT,sq_pos_of_pos hg]

theorem GridWarm.cost (ht : GridWarm g T) (hg : 0 < g) (hs : 0 < s)
    (ha : s ≤ 2^50*g) (hu : s ≤ 1/2^16) :
    let q := 1/2^30/g
    2^23*(1/2^29)*(spinScale q s+8/q)/q ≤ T ∧
      2^29*g/q ≤ T ∧ 2^23*g*spinScale q s ≤ T := by
  intro q
  have hq : 0 < q := by unfold q; positivity
  have he : g*q = 1/2^30 := by unfold q; field_simp
  have hb := ht.cap hg hs ha hu hq he
  have hx := spinScale_pos (q:=q) hs
  refine ⟨le_trans (le_of_eq ?_) hb,le_trans (le_of_eq ?_) ht.floor,?_⟩
  · unfold q
    field_simp
    ring
  · unfold q
    field_simp
  linarith only [hb,mul_pos hg hx,sq_pos_of_pos hg]

end Reduction

end Kondo
