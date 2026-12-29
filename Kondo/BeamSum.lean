module

public import Kondo.BeamTone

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

theorem beam_sum (o : V → ℕ) (q : Bool × Bool) (v : V → ℝ) :
    beamOp o q v = ∑ i, v i • beamOp o q (atom i) := by
  simp_rw [beam_atom,fieldOperator]
  rcases q with ⟨e,t⟩
  cases e <;> simp [beamOp,orient,Kondo.packet,transpose_sum,transpose_smul]

theorem ray_sum (k : Fin n) (q : Bool × Bool) (v : V → ℝ) :
    ray k q v = ∑ i, v i • ray k q (atom i) := by simp only [ray_atom]; rfl

theorem tax_atom {I : Type} [Fintype I] (i : I) : tax (atom i) = 1 := by
  simp [tax,atom,apply_ite abs]

theorem tax_ray (k : Fin n) (q : Bool × Bool) (v : V → ℝ) :
    tax (ray k q v) ≤ tax v := by
  unfold tax ray
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  simp_rw [abs_mul,← Finset.mul_sum]
  rw [← tax,tax_atom,mul_one]

end Chrono

end Reduction

end Kondo
