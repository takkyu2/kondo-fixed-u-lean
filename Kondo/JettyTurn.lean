module

public import Kondo.JettyRow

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

def HighFour (P : Matrix I I ℝ) (G : List I → ℝ) (a : ℝ) :=
  ∀ i (W : List I), W.length = 3 → |G (i::W) - blend (P i) G W| ≤ a

theorem HighFour.turn (h : HighFour P G a) (hg : Skew G) (ha : 0 ≤ a) (i : I)
    (hu : U.length = 3) (hv : ∀ v ∈ U, tax v ≤ 1) :
    |spread G (atom i::U) + spread G (U++[P i])| ≤ a := by
  have hh := spread_unit (U := U) ha (G := fun w => G (i::w) - blend (P i) G w)
    (fun w hw => h i w (hw.trans hu)) hv
  have hs := (spread_skew hg).swap U [P i] [] (by norm_num)
  rw [hu] at hs
  simp only [List.append_nil,List.singleton_append] at hs
  norm_num at hs
  rw [spread_sub,spread_blend,hs,sub_neg_eq_add,← spread_atom] at hh
  exact hh

end Chrono

end Reduction

end Kondo
