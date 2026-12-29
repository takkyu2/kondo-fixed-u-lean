module

public import Kondo.GoldenSpectral

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Golden

open Info

variable {I : Type} [Fintype I] [DecidableEq I]
  {U R : Matrix I I ℝ} {p q c P Q : I → ℝ} {t : ℝ}
  {V : Type} [Fintype V] {A B : Op V} {T : ℝ}

def weights (L : Levels A) (T : ℝ) := fun i => Real.exp (-L.e i/T)

theorem gram_heat (L : Levels A) (T : ℝ) :
    Info.gram L.U (weights L T) = heat A T := by
  unfold weights
  rw [Info.gram,← L.heat_rep,L.rep_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,
    L.right,one_mul,Matrix.mul_assoc,L.right,mul_one]

theorem gram_log (L : Levels A) (T : ℝ) :
    Info.gram L.U (fun i => Real.log (weights L T i)) = (-1/T) • A := by
  have hh : (fun i => Real.log (weights L T i)) = (-1/T) • L.e := by
    funext i
    rw [weights,Real.log_exp,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hh,Info.gram,diagonal_smul,mul_smul_comm,smul_mul_assoc]
  exact congrArg (fun B => (-1/T) • B) (Info.diagonalize L)

theorem trace_bound (ha : Aᵀ = A) (ht : 0 < T) (v : Config V → ℝ) :
    trace (heat (A-T • diagonal v) T) ≤
      trace (heat A T * diagonal (fun i => Real.exp (v i))) := by
  have hb : (A-T • diagonal v)ᵀ = A-T • diagonal v := by
    rw [transpose_sub,ha,transpose_smul,diagonal_transpose]
  obtain ⟨U⟩ := Levels.exists_of_symm hb
  obtain ⟨R⟩ := Levels.exists_of_symm ha
  have he : Info.gram U.U (fun i => Real.log (weights U T i)) -
      Info.gram R.U (fun j => Real.log (weights R T j)) = diagonal v := by
    rw [gram_log,gram_log,smul_sub,smul_smul,div_mul_cancel₀ _ ht.ne',neg_one_smul]
    abel
  have hx := drop U.right R.right (p := weights U T) (q := weights R T)
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) v (diagonal_shift U.left R.left he)
  rw [gram_heat,gram_heat] at hx
  simpa only [Matrix.trace,diag_apply,mul_diagonal] using hx

end Golden

end Kondo
