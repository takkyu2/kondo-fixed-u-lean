module

public import Kondo.JettyCorners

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

theorem HighFour.complete (h : HighFour P G a) (hg : Skew G) (ha : 0 ≤ a)
    (hp : schur P ≤ 1) (hl : ∀ i j k l, |spread G [P i,P j,P k,P l]| ≤ b)
    (i j k l : I) : |G [i,j,k,l]| ≤ 4*a + b := by
  have hh := add_le_add (h.cycle hg ha hp i j k l) (hl i j k l)
  have hb := (abs_add_le _ _).trans hh
  rw [sub_add_cancel] at hb
  exact hb

omit [Fintype I] in
theorem four_shape {W : List I} (hw : W.length = 4) :
    ∃ i j k l, W = [i,j,k,l] := by
  match W with
  | [i,j,k,l] => exact ⟨i,j,k,l,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hw

end Chrono

end Reduction

end Kondo
