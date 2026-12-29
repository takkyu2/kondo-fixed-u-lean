module

public import Kondo.StepPrice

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

theorem Lab.full_cost (hn : 0 < n) :
    Cap (z.fullStep (z.dt n) - z.trueStep (z.dt n)) (z.dt n * z.cheap n) := by
  simpa only [Pi.sub_apply,true_zero,full_zero,sub_self,sub_zero] using!
    slope_cap (z.fullStep-z.trueStep) (z.pos hn)

theorem Lab.empty_cost (hn : 0 < n) :
    Cap (z.emptyStep (z.dt n) - z.trueStep (z.dt n)) (z.dt n * z.rare n) := by
  simpa only [Pi.sub_apply,true_zero,empty_zero,sub_self,sub_zero] using!
    slope_cap (z.emptyStep-z.trueStep) (z.pos hn)

theorem Lab.basic_cost (hn : 0 < n) :
    Cap (z.trueStep (z.dt n)) (1+z.dt n * slopePay z.trueStep (z.dt n)) := by
  have he := Gaps.cap_identity.add (slope_cap z.trueStep (z.pos hn))
  rw [true_zero,add_sub_cancel] at he
  exact he

theorem Lab.true_cost (hn : 0 < n) : Cap (z.trueStep (z.dt n)) (z.tariff n) := by
  refine (z.basic_cost hn).mono (le_trans ?_ (z.tariff_le hn))
  unfold grow
  gcongr
  · exact (z.pos hn).le
  linarith [z.cheap_nn n,z.rare_nn n]

end Chrono

end Reduction

end Kondo
