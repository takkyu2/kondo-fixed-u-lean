module

public import Kondo.BeamSharp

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

variable {U : List (Beam V n)} {r : ℕ} (z : Lab V)

variable {δ d : ℝ} {x : Fog V n} {Y : List (Fog V n)}

theorem sum_time {I : Type} [Fintype I] (G : List I → ℝ)
    (W U : List (I → ℝ)) (x : Fin n → I → ℝ) :
    spread G (W ++ (∑ k, x k) :: U) = ∑ k, spread G (W ++ (x k)::U) := by
  simpa using spread_row G W U x (fun _ => 1)

theorem veil_sum (G : List (Strand V n) → ℝ)
    (U : List (Beam V n)) (x : Fog V n) (Y : List (Fog V n)) :
    spread G (U.map enc ++ (x::Y).map veil) =
      ∑ k, spread G ((U++[singleTime x k]).map enc ++ Y.map veil) := by
  simp only [List.map_cons,List.map_append,List.append_assoc,
    List.cons_append]
  exact sum_time _ _ _ (fun k => enc (singleTime x k))

end Chrono

end Reduction

end Kondo
