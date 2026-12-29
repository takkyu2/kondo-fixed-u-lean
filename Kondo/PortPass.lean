module

public import Kondo.PortStep

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I L M D : Type} {C U F : I → I → ℝ} {B : L → L → ℝ}
  {T : I → L} {A : D → L} {Z : I → D} {dt : ℝ} {i : I}
  {G : List M → List L → ℝ} {V J R : I → Poly I M}

variable [Fintype I] [Fintype M]

def push (U : I → I → ℝ) (R : I → Poly I M) (i : I) := ∑ j, U j i • R j

theorem Exact.insert {P Q : Poly I M} (e : Exact C U (joined dt C V) P Q)
    (h : Law dt B T V G) (hd : Split B T A Z C U)
    (ho : ∀ i, InSector 1 (V i)) (m : List M) (Y : List D) :
    evalF Q (insertions (limitState G A) Z m Y) =
      evalF P (insertions G T m (Y.map A)) := by
  have he := e _ (h.step hd ho m Y)
  have hb : boundary (window G T A Z m Y) = insertions (limitState G A) Z m Y := by
    funext k
    simp only [boundary,window,insertions,limitState,List.map_map,List.map_nil,List.nil_append,
      List.map_append]
  rw [hb] at he
  exact he

theorem Law.pass (h : Law dt B T V G) (hd : Split B T A Z C U)
    (ho : ∀ i, InSector 1 (V i))
    (he : ∀ i, Exact C U (joined dt C V) (V i) (R i)) :
    Law dt (fun x y => B (A x) (A y)) Z (push U R) (limitState G A) := by
  refine ⟨fun m => (h.skew m).map A,fun _ _ hh => h.finite _ _ hh,?_⟩
  intro m x Y
  have hu := h.root m (A x) (Y.map A)
  rw [remainder,cut_map (C := fun x y => B (A x) (A y)) B x A Y _ (fun _ => rfl)] at hu
  rw [hd.pull] at hu
  simp only [push,evalF_sum,evalF_scale,(he _).insert h hd ho]
  exact hu

end Reduction

end Kondo
