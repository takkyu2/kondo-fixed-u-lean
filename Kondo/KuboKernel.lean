module

public import Kondo.KuboTrapezoid

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {A B X Y : Matrix I I ℝ}

def pair (A X Y : Matrix I I ℝ) (s : ℝ) :=
  trace (bridge A A X s * Y)

def tr (Y : Matrix I I ℝ) : Matrix I I ℝ →L[ℝ] ℝ :=
  let f : Matrix I I ℝ →ₗ[ℝ] ℝ := {
    toFun := fun X => trace (X*Y)
    map_add' := fun X Z => by rw [add_mul,trace_add]
    map_smul' := fun a X => by rw [smul_mul_assoc,trace_smul]; rfl }
  ⟨f,f.continuous_of_finiteDimensional⟩

theorem pair_deriv (A X Y : Matrix I I ℝ) (s : ℝ) :
    HasDerivAt (pair A X Y) (pair A (comm A X) Y s) s :=
  (tr Y).hasFDerivAt.comp_hasDerivAt s (flow A A X s)

theorem pair_cont (A X Y : Matrix I I ℝ) : Continuous (pair A X Y) :=
  continuous_iff_continuousAt.mpr fun s => (pair_deriv A X Y s).continuousAt

omit [DecidableEq I] in
theorem tr_square (B : Matrix I I ℝ) : 0 ≤ trace (B*Bᵀ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

theorem pair_nonneg (ha : Aᵀ = A) (X : Matrix I I ℝ) (s : ℝ) : 0 ≤ pair A X Xᵀ s := by
  let P := exp ((s/2) • A)
  let Q := exp (((1-s)/2) • A)
  have trP : Pᵀ = P := by unfold P; rw [← Matrix.exp_transpose,transpose_smul,ha]
  have trQ : Qᵀ = Q := by unfold Q; rw [← Matrix.exp_transpose,transpose_smul,ha]
  have split (x : ℝ) : exp ((x/2) • A) * exp ((x/2) • A) = exp (x • A) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,add_halves]
  have he := tr_square (P*X*Q)
  rw [transpose_mul,transpose_mul,trP,trQ] at he
  rw [pair,bridge,← split s,← split (1-s)]
  change 0 ≤ trace (P*P*X*(Q*Q)*Xᵀ)
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm P]
  simpa only [Matrix.mul_assoc] using he

end Kubo

end Kondo
