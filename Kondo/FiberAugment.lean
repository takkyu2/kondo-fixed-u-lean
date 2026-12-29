module

public import Kondo.FiberScale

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

variable {I L V : Type} [Fintype I] [Fintype L] [Fintype V]
  {F R D A : I → I → ℝ} {s b a : ℝ} {q : I → ℕ}

theorem joint_recover (hf : ∀ i j, F j i = -F i j) (A : I → I → ℝ)
    (hs : 0 < s) (X Y : List I) :
    pf (joint F A) (X.map Sum.inl ++ Y.map Sum.inr) =
      amp s ^ Y.length * pf (adjusted F A s) (X.map Sum.inl ++ Y.map Sum.inr) := by
  rw [pf_scaling (adjusted_flip hf A s) (fun i => (tag_pos hs i).le) (by
    intro i j
    rw [adjusted,inverseTag,inverseTag]
    field_simp [(tag_pos hs i).ne',(tag_pos hs j).ne'])]
  rw [List.map_append,List.prod_append,List.map_map,List.map_map]
  have h : ((X.map ((tag s) ∘ Sum.inl))).prod = 1 := by
    exact (Noise.weight_const 1 X).trans (one_pow _)
  rw [h,one_mul]
  exact congrArg (· * _) (Noise.weight_const (amp s) Y)

theorem div_size (hs : 0 < s) {x : I → ℝ} (hx : size x ≤ 9*amp s) :
    size ((amp s)⁻¹ • x) ≤ 9 := by
  have hp := amp_pos hs
  apply le_of_sq_le_sq _ (by norm_num)
  rw [size_sq]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,← size_sq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg _) hx 2)
    (sq_nonneg _)).trans_eq (by field_simp)

end Chrono

end Reduction

end Kondo
