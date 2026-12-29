module

public import Kondo.StepDeriv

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

def Lab.cheap (n : ℕ) := slopePay (z.fullStep - z.trueStep) (z.dt n)
def Lab.rare (n : ℕ) := slopePay (z.emptyStep - z.trueStep) (z.dt n)
def Lab.grow (n : ℕ) := slopePay z.trueStep (z.dt n) + z.cheap n + z.rare n
def Lab.tariff (n : ℕ) := Real.exp (z.dt n * z.grow n)
def Lab.loss := budget (-z.free - offset z.B z.u - -z.core)

theorem Lab.cheap_limit : Tendsto z.cheap atTop (𝓝 0) := by
  have he := slope_rate z (z.full_deriv.sub z.true_deriv)
  rw [sub_self,budget_zero] at he
  exact he

theorem Lab.rare_limit : Tendsto z.rare atTop (𝓝 z.loss) :=
  slope_rate z (z.empty_deriv.sub z.true_deriv)

theorem Lab.grow_limit :
    Tendsto z.grow atTop (𝓝 (budget (-z.core) + 0 + z.loss)) :=
  ((slope_rate z z.true_deriv).add z.cheap_limit).add z.rare_limit

theorem Lab.cheap_nn (n : ℕ) : 0 ≤ z.cheap n := nonneg _
theorem Lab.rare_nn (n : ℕ) : 0 ≤ z.rare n := nonneg _
theorem Lab.grow_nn (n : ℕ) : 0 ≤ z.grow n :=
  add_nonneg (add_nonneg (nonneg _) (z.cheap_nn n)) (z.rare_nn n)

theorem Lab.tariff_le (_hn : 0 < n) : 1 + z.dt n*z.grow n ≤ z.tariff n := by
  rw [add_comm]; exact Real.add_one_le_exp _

theorem Lab.tariff_one (hn : 0 < n) : 1 ≤ z.tariff n :=
  (le_add_of_nonneg_right (mul_nonneg (z.pos hn).le (z.grow_nn n))).trans (z.tariff_le hn)

end Chrono

end Reduction

end Kondo
