module

public import Kondo.BeamRead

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

variable {I : Type} [Fintype I] {G : List I → ℝ}

theorem spread_position {F : Fin n → I → ℝ} {U : V → Fin n → I → ℝ}
    (hl : L.Nodup) (hk : k ∈ L) (d : V → ℝ) (h : F k = ∑ i, d i • U i k)
    (he : ∀ i j, j ≠ k → U i j = F j) :
    spread G (L.map F) = ∑ i, d i * spread G (L.map (U i)) := by
  obtain ⟨P,Q,rfl⟩ := List.append_of_mem hk
  have hx := (List.nodup_append.mp hl).2
  have h1 (i : V) : P.map (U i) = P.map F := List.map_congr_left fun j hj =>
    he i j (hx.2 _ hj _ (by simp))
  have h2 (i : V) : Q.map (U i) = Q.map F := List.map_congr_left fun j hj =>
    he i j (by rintro rfl; exact (List.nodup_cons.mp hx.1).1 hj)
  simp only [List.map_append,List.map_cons,h1,h2,h]
  exact spread_row _ _ _ _ _

end Chrono

end Reduction

end Kondo
