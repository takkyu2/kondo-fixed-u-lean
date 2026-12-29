module

public import Kondo.StepBudget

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

def Lab.trueStep (t : ℝ) := exp ((-t) • z.core)
def Lab.emptyStep (t : ℝ) := exp ((-t) • z.free) * kick z.B z.u t
def Lab.fullStep (t : ℝ) := z.emptyStep t * Tied.piece (0 : V → ℝ) z.g z.u 0 t

@[simp] theorem Lab.true_zero : z.trueStep 0 = 1 := by simp [trueStep]
@[simp] theorem Lab.empty_zero : z.emptyStep 0 = 1 := by simp [emptyStep,kick]
@[simp] theorem Lab.full_zero : z.fullStep 0 = 1 := by simp [fullStep]

theorem Lab.true_deriv : HasDerivAt z.trueStep (-z.core) 0 := by
  change HasDerivAt (fun t => z.trueStep t) _ _
  simpa [trueStep,smul_neg,neg_smul] using!
    hasDerivAt_exp_smul_const (-z.core) (0:ℝ)

theorem Lab.empty_deriv :
    HasDerivAt z.emptyStep (-z.free - offset z.B z.u) 0 := by
  have ha : HasDerivAt (kick z.B z.u) (-offset z.B z.u) (0:ℝ) := by
    simpa [kick] using! ((hasDerivAt_const (0:ℝ) (1:Op V)).sub
      ((hasDerivAt_id' (0:ℝ)).smul_const (offset z.B z.u)))
  change HasDerivAt (fun t => z.emptyStep t) _ _
  simpa [emptyStep,kick,smul_neg,neg_smul,sub_eq_add_neg] using!
    (hasDerivAt_exp_smul_const (-z.free) (0:ℝ)).mul ha

end Chrono

end Reduction

end Kondo
