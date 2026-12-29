module

public import Kondo.TempoClock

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

theorem movie_read (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J))
    (hd : ∀ k, Only (D k)) (hs : Only S)
    (hr : Fits R M) (he : (-1:ℝ)^(scheduled R).length = 1) (g u : ℝ) :
    let t := rowStep T n
    let ν := gibbs (kinetic o J) T false
    expand id (stream V M) t g u 0 (markedCov (onGrid E T n) (stream V M))
      (watch ν M D S) (scheduled R) =
      trace (runTime (kinetic o J) t (slice o M D R g u t) * S) / trace (heat (kinetic o J) T) := by
  intro t ν
  obtain ⟨h₁,h₂⟩ := movie_slots M D R
  have hz := movie_order D hr (step_pos ht hn)
  have hv := events ho hj ht E (movie_good M R hd) hz hs (by rwa [h₂]) t g u
  dsimp only at hv
  rw [h₁,h₂,observe_movie] at hv
  refine hv.trans ?_
  rw [movie,backwards_flat]
  have hf (k : Fin n) := action_frame ho J M (hd k) R g u t
  rw [funext hf]
  exact thermal_line hn _ _ _ T

end Chrono

end Reduction

end Kondo
