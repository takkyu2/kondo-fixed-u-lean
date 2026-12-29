module

public import Kondo.BeamSort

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

variable {V : Type} {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

def cover (s : Finset (Fin n)) (l : Pick V n) : Set (Fin n) :=
  ↑(s ∪ (l.map (fun x => x.1.1)).toFinset)

theorem chart_fits (s : Finset (Fin n)) (l : Pick V n)
    (q : Fin n → Bool × Bool) (i : Fin n → V) : Fits (chart s q i) (cover s l) := by
  intro k hk
  exact ite_eq_right fun h => hk (mem_union_left _ h)

theorem chart_masked (s : Finset (Fin n)) (l : Pick V n) : Masked l (cover s l) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩))

theorem cover_card (s : Finset (Fin n)) (l : Pick V n) :
    (cover s l).toFinset.card ≤ s.card + l.length := by
  have hh (A : Set (Fin n)) (k : Fin n) : k ∈ A.toFinset ↔ k ∈ A := by simp
  rw [show (cover s l).toFinset = s ∪ (l.map fun x => x.1.1).toFinset by ext; rw [hh];rfl]
  exact (card_union_le ..).trans (Nat.add_le_add_left
    ((List.toFinset_card_le _).trans_eq (List.length_map ..)) _)

end Chrono

end Reduction

end Kondo
