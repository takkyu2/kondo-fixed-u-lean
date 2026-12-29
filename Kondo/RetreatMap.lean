module

public import Kondo.FiberFinite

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

omit [Fintype M] in
theorem narrow (h : Reproduces B T D) (W : Weight I M) (F R : I → I → ℝ)
    (m : List M) (X : List I) :
    unfoldWeight W F R B T m (X.map T) = unfoldWeight W F R D id m X := by
  unfold unfoldWeight
  apply congrArg (W m)
  funext Y
  have he (x y : I ⊕ I) :
      extend F R B T (Sum.map id T x) (Sum.map id T y) = extend F R D id x y := by
    cases x <;> cases y <;> simp only [Sum.map_inl,Sum.map_inr,id_eq,extend,h.2]
  have hp := pf_map _ (Sum.map id T) (Y.map Sum.inl ++ X.map Sum.inr) he
  simpa only [List.map_append,List.map_map,Function.comp_def,Sum.map_inl,Sum.map_inr,
    id_eq] using hp

end Chrono

end Reduction

end Kondo
