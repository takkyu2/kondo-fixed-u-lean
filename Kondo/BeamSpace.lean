module

public import Kondo.BeamAtomic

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

abbrev Beam (V : Type) (n : ℕ) := Fin n × (Bool × Bool) × (V → ℝ)

def enc (b : Beam V n) := ray b.1 b.2.1 b.2.2
def volume (b : Beam V n) := size b.2.2
def rent (b : Beam V n) := tax b.2.2
def instruments (L : List (Beam V n)) := (L.map Prod.fst).toFinset

variable {U : List (Beam V n)}

omit [Fintype V] in
theorem choose_beam (hu : (U.map Prod.fst).Nodup) :
    ∃ (q : Fin n → Bool × Bool) (p : Fin n → V → ℝ),
      ∀ i ∈ U, q i.1 = i.2.1 ∧ p i.1 = i.2.2 := by
  induction U with
  | nil => exact ⟨fun _ => (false,false),fun _ => 0,by simp⟩
  | cons i U ih =>
    rw [List.map_cons,List.nodup_cons] at hu
    obtain ⟨q,p,hp⟩ := ih hu.2
    refine ⟨Function.update q i.1 i.2.1,Function.update p i.1 i.2.2,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · simp
    have hn : j.1 ≠ i.1 := fun he => hu.1 (List.mem_map.mpr ⟨j,hj,he⟩)
    rw [Function.update_of_ne hn,Function.update_of_ne hn]
    exact hp j hj

end Chrono

end Reduction

end Kondo
