module

public import Kondo.GapsMax

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Gaps

variable {V : Type} [Fintype V] {A B D E X Y : Op V} {L P Q : List (Op V)} {n k : ℕ}
  {S : Set (Op V)} {r : ℝ}

def palette (L : List (Op V)) : Set (Op V) :=
  insert 1 ({A | A ∈ L} ∪ Matrix.transpose '' {A | A ∈ L})

theorem palette_finite (L : List (Op V)) : (palette L).Finite :=
  ((List.finite_toSet L).union ((List.finite_toSet L).image Matrix.transpose)).insert _

theorem palette_valid (hl : ∀ A ∈ L, Cap A 1) : Family (palette L) := by
  refine ⟨Set.mem_insert _ _,?_,?_⟩
  · intro A hA
    rcases hA with rfl|h|⟨B,h,rfl⟩
    · rw [transpose_one]; exact Set.mem_insert _ _
    · exact Or.inr (Or.inr ⟨_,h,rfl⟩)
    rw [transpose_transpose]; exact Or.inr (Or.inl h)
  intro A hA
  rcases hA with rfl|h|⟨B,h,rfl⟩
  · exact cap_identity
  · exact hl _ h
  exact (hl _ h).tr

/-- A discrete trace Hölder bound. Cutting through contractions at antipodal
positions and reflecting either half removes every insertion at a maximizing word. -/
theorem hold (he : Eᵀ = E) (hl : ∀ A ∈ L, Cap A 1) (hn : Even L.length) :
    |trace (run E L)| ≤ |trace (E^L.length)| := by
  obtain ⟨k,hk⟩ := hn
  cases k with
  | zero =>
    rw [List.length_eq_zero_iff.mp (show L.length = 0 from hk)]
    simp [run]
  | succ k =>
    have hb : L ∈ book (palette L) (k+1+(k+1)) :=
      ⟨hk,fun _ h => Or.inr (Or.inl h)⟩
    obtain ⟨P,hP⟩ := exists_optimal (palette_finite L) hb E
    rw [hk]
    exact (hP.2 L hb).1.trans_eq (hP.score (palette_valid hl) he)

end Gaps

end Reduction

end Kondo
