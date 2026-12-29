module

public import Kondo.JettyTurn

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

open Kondo.Gas

variable {I : Type} [Fintype I] {A B C D F R P : Matrix I I ℝ}
  {x y z w i j : I} {a b t s g u q δ dt : ℝ}
  {G H : List I → ℝ} {U : List (I → ℝ)} {m n : ℕ}

theorem HighFour.cycle (h : HighFour P G a) (hg : Skew G) (ha : 0 ≤ a)
    (hp : schur P ≤ 1) (i j k l : I) :
    |G [i,j,k,l] - spread G [P i,P j,P k,P l]| ≤ 4*a := by
  have h₁ := h.turn hg ha i (U := [atom j,atom k,atom l]) rfl
    (by simp [tax_atom])
  have h₂ := h.turn hg ha j (U := [atom k,atom l,P i]) rfl
    (by simp [tax_atom,row_unit_tax hp])
  have h₃ := h.turn hg ha k (U := [atom l,P i,P j]) rfl
    (by simp [tax_atom,row_unit_tax hp])
  have h₄ := h.turn hg ha l (U := [P i,P j,P k]) rfl
    (by simp [row_unit_tax hp])
  have he := spread_atoms G [i,j,k,l]
  simp only [List.map_cons,List.map_nil] at he
  simp only [List.cons_append,List.nil_append,he,abs_le] at h₁ h₂ h₃ h₄
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

end Chrono

end Reduction

end Kondo
