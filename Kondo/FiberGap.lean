module

public import Kondo.FiberGram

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

theorem Focus.gap_pf (h : Focus F R D A s) (hf : ∀ i j, F j i = -F i j)
    (W : List I) : |pf (gap F D A) W| ≤ (36*amp s)^W.length := by
  obtain ⟨L,inst,⟨f⟩⟩ := h.gram
  let g := gapGram hf h f
  let t : Noise.Tri L (gap F D A) (fun _ => 0) (18*amp s) :=
    ⟨g.left,g.right,g.pos,fun i j _ => (dotProduct_comm ..).trans (g.eq i j),
      g.left_le,g.right_le⟩
  rw [show 36*amp s = 18*amp s + 18*amp s by ring]
  exact t.bound g.skew W

theorem Focus.gap_add (_h : Focus F R D A s) (i j : I) :
    gap F D A i j + bilinear F (A i) (A j) = D i j := sub_add_cancel _ _

end Chrono

end Reduction

end Kondo
