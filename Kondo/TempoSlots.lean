module

public import Kondo.TempoOrder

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

theorem frame_slots (M : Set (Fin n)) (D : Fin n → Op V) (R : Script V n) (k : Fin n) :
    slotsOf (frame M D R k) = passSites V M k ∧
    inputs (frame M D R k) = notes R [k] := by
  unfold frame
  generalize passSites V M k = Z
  induction Z with
  | nil => cases h : R k <;> simp [notes,h,inputs,slotsOf]
  | cons x Z ih => exact ⟨congrArg (x :: ·) ih.1,ih.2⟩

theorem movie_slots (M : Set (Fin n)) (D : Fin n → Op V) (R : Script V n) :
    slotsOf (movie M D R) = stream V M ∧ inputs (movie M D R) = scheduled R := by
  unfold movie stream scheduled
  generalize List.finRange n = L
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons k L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,
      show ∀ a b : List (Act V n), slotsOf (a++b) = slotsOf a ++ slotsOf b
        from fun a b => List.filterMap_append,
      show ∀ a b : List (Act V n), inputs (a++b) = inputs b ++ inputs a from
        fun a b => by rw [inputs,inputs,inputs,List.filterMap_append,List.reverse_append],
      (frame_slots M D R k).1,(frame_slots M D R k).2,ih.1,ih.2]
    simp [notes]

theorem stream_filter (V : Type) [Fintype V] (M : Set (Fin n)) :
    stream V M = (ticks V n).filter (fun x => decide (x.1 ∉ M)) := by
  rw [stream,ticks,List.filter_flatMap]
  congr 1
  funext k
  by_cases h : k ∈ M <;> simp [passSites,h,List.filter_map,bandSites,Function.comp_def]

end Chrono

end Reduction

end Kondo
