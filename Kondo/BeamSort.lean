module

public import Kondo.BeamSum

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

def times (s : Finset (Fin n)) := (List.finRange n).reverse.filter (fun k => decide (k ∈ s))

theorem times_distinct (s : Finset (Fin n)) : (times s).Nodup :=
  (List.nodup_reverse.mpr (List.nodup_finRange n)).filter _

@[simp] theorem time_mem (s : Finset (Fin n)) (k : Fin n) : k ∈ times s ↔ k ∈ s := by
  simp [times]

theorem times_set (s : Finset (Fin n)) : (times s).toFinset = s := by ext; simp

theorem times_len (s : Finset (Fin n)) : (times s).length = s.card := by
  rw [← List.toFinset_card_of_nodup (times_distinct s),times_set]

def chart (s : Finset (Fin n)) (q : Fin n → Bool × Bool) (i : Fin n → V) : Script V n :=
  fun k => if k ∈ s then some ((q k).1,i k,(q k).2) else none

omit [Fintype V] in
theorem chart_notes (s : Finset (Fin n)) (q : Fin n → Bool × Bool) (i : Fin n → V) :
    scheduled (chart s q i) =
      (times s).map (fun k => whenAt k ((q k).1,i k,(q k).2)) := by
  unfold scheduled times notes
  generalize (List.finRange n).reverse = L
  induction L with
  | nil => rfl
  | cons k L ih =>
    by_cases h : k ∈ s <;> simp [chart,h] at ih ⊢ <;> exact ih

end Chrono

end Reduction

end Kondo
