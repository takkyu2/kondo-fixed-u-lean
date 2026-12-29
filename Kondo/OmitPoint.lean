module

public import Kondo.OmitTally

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

variable (z : Lab V)

def Lab.debit := z.fee * rowError V z.T 4

theorem Lab.fee_pos : 0 < z.fee := Real.exp_pos _
theorem Lab.debit_nn : 0 ≤ z.debit := mul_nonneg z.fee_pos.le (rowError_nn _ _ _)

def Lab.forced (M : Set (Fin n)) (l : Pick V n) (R : Script V n) :=
  force z.o z.J z.B M l R z.T z.g z.u

theorem Lab.omit (hn : 0 < n) (r : MildRow (z.dt n) z.g z.u 4)
    (hr : Fits R M) (he : (-1:ℝ)^(scheduled R).length = 1)
    (hl : Masked l M) (hd : (l.map Prod.fst).Nodup) :
    |z.value l (scheduled R) - trace (z.forced M l R * z.S) / z.Z₀| ≤
      z.debit * 4^(scheduled R).length * M.toFinset.card * z.dt n := by
  have hh := omit_cost (W := scheduled R) z.temp hn r z.flip (z.paid hn l)
    (grid_bound z.E z.temp hn) M
  unfold value forced Z₀ Lab.free
  rw [← forced_grid z.order z.hop z.temp hn z.E z.spin z.probe hr he hl hd z.g z.u]
  exact hh

end Chrono

end Reduction

end Kondo
