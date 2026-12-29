module

public import Kondo.PortExtension

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

/-- An insertion polynomial acts on the free word functional. The first
list denotes additional marked insertions, in their original order. -/
abbrev Weight (I M : Type) := List M → (List I → ℝ) → ℝ

variable {I L M D : Type} {C U F : I → I → ℝ} {B : L → L → ℝ}
  {T : I → L} {A : D → L} {Z : I → D} {dt : ℝ} {i : I}
  {G : List M → List L → ℝ} {V J R : I → Poly I M}
variable {P K : I → I → ℝ} {D' : D → D → ℝ}
variable {W W' : Weight I M} {O Q : Poly I M} [Fintype I]

def unfoldWeight (W : Weight I M) (F P : I → I → ℝ) (B : L → L → ℝ) (T : I → L)
    (m : List M) (Y : List L) := W m fun X =>
  pf (extend F P B T) (X.map Sum.inl ++ Y.map Sum.inr)

theorem Split.lift (hd : Split B T A Z C U) (W : Weight I M) (F P : I → I → ℝ) :
    limitState (unfoldWeight W F P B T) A =
      unfoldWeight W F (mult P U) (fun i j => B (A i) (A j)) Z := by
  funext m Y
  unfold limitState unfoldWeight
  apply congrArg (W m)
  funext X
  have hv := pf_map _ (Sum.map id A) (X.map Sum.inl ++ Y.map Sum.inr)
    (extend_compose P hd F)
  simpa only [List.map_append,List.map_map,Function.comp_def,Sum.map_inl,Sum.map_inr,id_eq]
    using hv

structure Effective [Fintype M] (W : Weight I M) (dt : ℝ) (F P K : I → I → ℝ)
    (V : I → Poly I M) : Prop where
  flip : ∀ i j, K j i = -K i j
  odd : ∀ i, InSector 1 (V i)
  law : ∀ {L : Type} {B : L → L → ℝ} {T : I → L}, Reproduces B T K →
    Law dt B T V (unfoldWeight W F P B T)

/-- Representation of a second insertion against the same dressed state. -/
def Observes (W W' : Weight I M) (F P K : I → I → ℝ) (O : Poly I M) :=
  ∀ ⦃L : Type⦄ ⦃B : L → L → ℝ⦄ ⦃T : I → L⦄, Reproduces B T K →
    ∀ m Y, unfoldWeight W' F P B T m Y =
      evalF O (insertions (unfoldWeight W F P B T) T m Y)

theorem unfold_empty (W : Weight I M) (F P : I → I → ℝ) (B : L → L → ℝ)
    (T : I → L) (m : List M) :
    unfoldWeight W F P B T m [] = W m (pf F) := by
  unfold unfoldWeight
  apply congrArg (W m)
  funext X
  rw [List.map_nil,List.append_nil]
  exact pf_map _ Sum.inl _ (fun _ _ => rfl)

end Reduction

end Kondo
