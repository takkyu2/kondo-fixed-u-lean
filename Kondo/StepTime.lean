module

public import Kondo.StepGibbs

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

variable {I : Type}

theorem pass_heat (A : Op V) (F : I → Op V) (Y : List I) :
    backwards (fun i => A * F i) Y * A = A * backwards (fun i => F i * A) Y := by
  induction Y with
  | nil => simp [backwards]
  | cons i Y ih =>
    rw [backwards_cons,backwards_cons,← mul_assoc,ih]
    simp only [mul_assoc]

theorem turn_heat (A : Op V) (F : I → Op V) (Y : List I) :
    trace (backwards (fun i => A * F i) Y) = trace (backwards (fun i => F i * A) Y) := by
  cases Y with
  | nil => rfl
  | cons i Y =>
    rw [backwards_cons,backwards_cons,← mul_assoc,pass_heat,mul_assoc,trace_mul_comm,
      mul_assoc]

theorem Lab.symm_step (t : ℝ) : (z.trueStep t)ᵀ = z.trueStep t := by
  rw [trueStep,← Matrix.exp_transpose,transpose_smul,z.core_symm]

theorem Lab.step_pow (hn : 0 < n) : z.trueStep (z.dt n) ^ n = heat z.core z.T := by
  rw [trueStep,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_neg,dt,step_exact _ hn,← neg_div]
  rfl

end Chrono

end Reduction

end Kondo
