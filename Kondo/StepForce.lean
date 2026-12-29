module

public import Kondo.StepBare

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

theorem Lab.pretend_cost (hn : 0 < n)
    (M : Set (Fin n)) (l : Pick V n) (R : Script V n) (k : Fin n) :
    Cap (z.pretend M l R k) (z.tariff n) := by
  unfold pretend
  have ha : Cap (if k ∈ M then z.emptyStep (z.dt n) else z.fullStep (z.dt n))
      (z.tariff n) := by
    split
    · exact z.empty_pay hn
    exact z.full_pay hn
  simpa only [mul_one] using! ha.mul (z.play_cap l R k)

theorem Lab.pretend_diff (hn : 0 < n)
    (M : Set (Fin n)) (l : Pick V n) (R : Script V n) (k : Fin n) :
    Cap (z.pretend M l R k - z.trueStep (z.dt n) * z.play l R k) (z.charge M k) := by
  rw [pretend,← sub_mul]
  have ha : Cap ((if k ∈ M then z.emptyStep (z.dt n) else z.fullStep (z.dt n))
      - z.trueStep (z.dt n)) (z.charge M k) := by
    unfold Lab.charge
    split
    · exact (z.empty_cost hn).mono (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (z.cheap_nn _)) (z.pos hn).le)
    rw [add_zero]; exact z.full_cost hn
  simpa only [mul_one] using! ha.mul (z.play_cap l R k)

end Chrono

end Reduction

end Kondo
