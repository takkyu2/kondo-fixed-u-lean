module

public import Kondo.OmitKick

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
  {A B S Y : Op V} {T g u : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

/-- Finite-volume data for a mixed spin-electron response. -/
structure Lab (V : Type) [Fintype V] where
  o : V → ℕ
  J : V → V → ℝ
  E : Levels (oneBody J)
  B : Op V
  S : Op V
  T : ℝ
  g : ℝ
  u : ℝ
  order : Function.Injective o
  hop : ∀ i j, J i j = J j i
  spin : Only B
  symm : Bᵀ = B
  probe : Only S
  unit : Cap S 1
  temp : 0 < T
  weak : |g| ≤ 1
  fixed : |u| ≤ 1

variable (z : Lab V)

def Lab.dt (n : ℕ) := rowStep z.T n
def Lab.obs (n : ℕ) := test z.o z.J z.B z.S z.T z.u n
def Lab.fee := reserve z.B z.T z.u
def Lab.F (n : ℕ) := gridCov z.E z.T n
def Lab.value (l : Pick V n) (W : List (Gas.Field (Slot V n))) :=
  expand id (ticks V n) (z.dt n) z.g z.u 0 (z.F n) (attach l (z.obs n)) W

theorem Lab.paid (hn : 0 < n) (l : Pick V n) :
    Paid z.fee (attach l (z.obs n)) :=
  (pay_test z.o z.B z.u z.hop z.temp hn z.unit).tagged _

theorem Lab.limit : Tendsto z.dt atTop (𝓝 0) :=
  tendsto_nhdsWithin_iff.mp (step_limit z.temp) |>.1

theorem Lab.pos (hn : 0 < n) : 0 < z.dt n := step_pos z.temp hn

theorem Lab.mild (hp : 1 ≤ p) : ∀ᶠ n in atTop, MildRow (z.dt n) z.g z.u p := by
  filter_upwards [eventually_gt_atTop 0,z.limit.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hd
  exact ⟨(z.pos hn).le,le_of_lt hd,z.weak,z.fixed,hp⟩

end Chrono

end Reduction

end Kondo
