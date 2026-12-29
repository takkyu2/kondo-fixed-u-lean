module

public import Kondo.MeasurementLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Info Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}

open Fluctuation

def measured (η : V → ℝ) (s : ℝ) :=
  diagonal (fun i => Real.exp (2*s*value η i))

theorem unshift (η : V → ℝ) (s r : ℝ) :
    diagonal (fun i => Real.exp (2*s*value η i - r)) =
      Real.exp (-r) • measured η s := by
  rw [measured,← diagonal_smul]
  congr 1
  funext i
  rw [Pi.smul_apply,smul_eq_mul,← Real.exp_add,sub_eq_neg_add]

theorem price {δ : ℝ} (ha : Aᵀ = A) (ht : 0 < T)
    (hc : ∀ r, let D := diagonal (envelope η s r)
               let ω := gibbs A T false
               ω (D*A*D) - ω (D*D*A) ≤ δ*ω (D*D)) :
    trace (heat A T * measured η s) ≤
      Real.exp (δ/T)*trace (heat (A-(2*T*s) • M η) T) := by
  let B := A-(2*T*s) • M η
  have hb : Bᵀ = B := by rw [show B = _ from rfl,transpose_sub,transpose_smul,ha,M_trans]
  have hx := Thermo.positive ha T
  have hy := Thermo.positive hb T
  let r := δ/T + Real.log (trace (heat B T)) - Real.log (trace (heat A T))
  have he : free A T - free B T + δ ≤ T*r := by
    rw [free,free]
    dsimp [r]
    apply le_of_eq
    field_simp
    ring
  have h := envelope_test ha ht r (hc r) he
  rw [unshift,map_smul,smul_eq_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at h
  dsimp only [r] at h
  rw [Real.exp_sub,Real.exp_add,Real.exp_log hx,Real.exp_log hy] at h
  rw [Warm.partition A T] at hx h
  rw [Warm.mean hx,mul_comm]
  exact (le_div_iff₀ hx).mp h

end Measurement

end Kondo
