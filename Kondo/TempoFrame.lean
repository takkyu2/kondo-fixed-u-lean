module

public import Kondo.ChronoAll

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

abbrev Act (V : Type) (n : ℕ) := Event (Slot V n) V
abbrev Script (V : Type) (n : ℕ) := Fin n → Option (Gas.Field V)

def whenAt (k : Fin n) (x : Gas.Field V) : Gas.Field (Slot V n) :=
  (x.1, (k,x.2.1), x.2.2)

def bandSites (V : Type) [Fintype V] (k : Fin n) :=
  (siteList V).map (Prod.mk k)

def passSites (V : Type) [Fintype V] (M : Set (Fin n)) (k : Fin n) :=
  if k ∈ M then [] else bandSites V k

def stream (V : Type) [Fintype V] (M : Set (Fin n)) :=
  (List.finRange n).flatMap (passSites V M)

def notes (R : Script V n) (L : List (Fin n)) :=
  L.filterMap fun k => (R k).map (whenAt k)

def scheduled (R : Script V n) := notes R (List.finRange n).reverse

def frame (M : Set (Fin n)) (D : Fin n → Op V) (R : Script V n) (k : Fin n) :
    List (Act V n) :=
  (passSites V M k).map bulk ++ ((R k).toList.map (fun e => leg (whenAt k e)) ++ [spin (D k)])

def movie (M : Set (Fin n)) (D : Fin n → Op V) (R : Script V n) :=
  (List.finRange n).flatMap (frame M D R)

def Fits (R : Script V n) (M : Set (Fin n)) := ∀ k, k ∉ M → R k = none

theorem movie_good (M : Set (Fin n)) (R : Script V n) (hd : ∀ k, Only (D k)) :
    ∀ p ∈ movie M D R, admissible p := by
  intro p hp
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hp
  simp only [frame,List.mem_append,List.mem_map,List.mem_singleton] at hk
  rcases hk with ⟨i,_,rfl⟩|⟨e,_,rfl⟩|rfl
  · trivial
  · trivial
  exact hd k

end Chrono

end Reduction

end Kondo
