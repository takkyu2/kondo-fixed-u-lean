module

public import Kondo.FiberOrder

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

theorem Focus.joint_bound (h : Focus F R D A s) (hf : ∀ i j, F j i = -F i j)
    (t : Noise.Tri V F q 2) (X Y : List I) :
    |pf (joint F A) (X.map Sum.inl ++ Y.map Sum.inr)| ≤
      (22*amp s)^Y.length * 22^X.length := by
  obtain ⟨L,inst,⟨f⟩⟩ := h.gram
  have hp := amp_pos h.small
  rw [joint_recover hf A h.small,abs_mul,abs_of_pos (pow_pos hp _)]
  refine (mul_le_mul_of_nonneg_left ((wide h t f).bound (adjusted_flip hf A s) _)
    (pow_nonneg hp.le _)).trans_eq ?_
  rw [List.length_append,List.length_map,List.length_map,pow_add,mul_pow]
  norm_num
  ring

end Chrono

end Reduction

end Kondo
