module

public import Kondo.TempoFrame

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

open scoped List

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

theorem frame_places (M : Set (Fin n)) (D : Fin n → Op V) (R : Script V n) (k : Fin n) :
    places (frame M D R k) =
      passSites V M k ++ (R k).toList.map (fun e => (k,e.2.1)) := by
  unfold frame
  generalize passSites V M k = Z
  induction Z with
  | nil => cases R k <;> rfl
  | cons x Z ih => exact congrArg (x :: ·) ih

theorem frame_sub (D : Fin n → Op V) (h : Fits R M) (k : Fin n) :
    places (frame M D R k) <+ bandSites V k := by
  rw [frame_places,passSites]
  split
  next hk =>
    cases hx : R k with
    | none => exact List.nil_sublist _
    | some e =>
      change [(k,e.2.1)] <+ _
      simp [bandSites,siteList]
  next hk => simp [h _ hk]

theorem movie_sub (D : Fin n → Op V) (h : Fits R M) :
    places (movie M D R) <+ ticks V n := by
  unfold movie ticks
  generalize List.finRange n = L
  induction L with
  | nil => exact List.Sublist.refl _
  | cons k L ih =>
    rw [List.flatMap_cons,List.flatMap_cons,show ∀ a b : List (Act V n),
        places (a++b) = places a ++ places b from fun a b => List.filterMap_append]
    exact (frame_sub D h k).append ih

theorem movie_order (D : Fin n → Op V) (h : Fits R M) (ht : 0 < dt) :
    (places (movie M D R)).Pairwise (earlier Prod.snd (clock dt)) :=
  (tick_order _ _ ht).sublist (movie_sub D h)

end Chrono

end Reduction

end Kondo
