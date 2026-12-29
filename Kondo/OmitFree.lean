module

public import Kondo.OmitSlots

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

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

theorem grid_tri (E : Levels (oneBody J)) (ht : 0 < T) (hn : 0 < n) :
    Nonempty (Noise.Tri (Noise.Index V n ⊕ (Bool × Bool × Slot V n))
      (gridCov E T n) Noise.order 2) := by
  rw [grid_eq,show (2:ℝ)=1+1 by norm_num]
  exact ⟨(Noise.table E ht hn).sub (liftSpin (charge _)).gram⟩

theorem grid_bound (E : Levels (oneBody J)) (ht : 0 < T) (hn : 0 < n)
    (w : List (Gas.Field (Slot V n))) : |pf (gridCov E T n) w| ≤ 4^w.length := by
  obtain ⟨q⟩ := grid_tri E ht hn
  simpa only [show (2:ℝ)+2=4 by norm_num] using q.bound (grid_skew _ _ _) w

end Chrono

end Reduction

end Kondo
