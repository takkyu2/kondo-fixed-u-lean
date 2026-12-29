module

public import Kondo.StepError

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

theorem Lab.full_pay (hn : 0 < n) : Cap (z.fullStep (z.dt n)) (z.tariff n) := by
  have h := (z.full_cost hn).add (z.basic_cost hn)
  rw [sub_add_cancel] at h
  refine h.mono (le_trans ?_ (z.tariff_le hn))
  unfold grow
  linarith only [mul_nonneg (z.pos hn).le (z.rare_nn n)]

theorem Lab.empty_pay (hn : 0 < n) : Cap (z.emptyStep (z.dt n)) (z.tariff n) := by
  have h := (z.empty_cost hn).add (z.basic_cost hn)
  rw [sub_add_cancel] at h
  refine h.mono (le_trans ?_ (z.tariff_le hn))
  unfold grow
  linarith only [mul_nonneg (z.pos hn).le (z.cheap_nn n)]

theorem field_cost (ho : Function.Injective o) (x : Option (Gas.Field V)) :
    Cap (fieldOperator o x) 1 := by
  rcases x with _|⟨p,i,t⟩
  · exact Gaps.cap_identity
  cases p
  · exact cap_electron ho i t
  exact (cap_electron ho i t).tr

end Chrono

end Reduction

end Kondo
