module

public import Kondo.BeamCalc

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

omit [Fintype V] in
theorem resolve [Nonempty V] (hp : ∀ k ∈ s, ∃ i, p k = atom i) :
    ∃ i : Fin n → V, ∀ k ∈ s, p k = atom (i k) := by
  have he (k : Fin n) : ∃ i, k ∈ s → p k = atom i := by
    by_cases h : k ∈ s
    · obtain ⟨i,hi⟩ := hp k h
      exact ⟨i,fun _ => hi⟩
    exact ⟨Classical.arbitrary V,fun hk => False.elim (h hk)⟩
  exact Classical.axiomOfChoice he

theorem rays_atoms {i : Fin n → V} (hp : ∀ k ∈ s, p k = atom (i k))
    (q : Fin n → Bool × Bool) :
    rays s q p = (scheduled (chart s q i)).map atom := by
  rw [chart_notes,rays,List.map_map]
  apply List.map_congr_left
  intro k hk
  rw [hp k ((time_mem s k).mp hk),ray_atom]
  rfl

theorem Lab.fm_atoms (z : Lab V) {i : Fin n → V} (hp : ∀ k ∈ s, p k = atom (i k))
    (q : Fin n → Bool × Bool) (l : Pick V n) :
    z.fm s l q p = z.play l (chart s q i) := by
  funext k
  by_cases hk : k ∈ s
  · simp only [Lab.fm,play,chart,ite_eq_left hk,hp k hk,beam_atom]
  simp only [Lab.fm,play,chart,ite_eq_right hk,fieldOperator]

end Chrono

end Reduction

end Kondo
