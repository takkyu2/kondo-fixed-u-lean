module

public import Kondo.TempoMasks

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

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {m : ℕ}

theorem start_eq (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody (cubeJ m))) :
    start E n (rowStep T n) T =
      markedCov (onGrid (selectModes (to_free E)) T n) (ticks _ n) := by
  rw [Mesh.on_grid E ht hn,marked_all _ (step_pos ht hn) (tick_surface _ _)]
  rfl

end Chrono

end Reduction

end Kondo
