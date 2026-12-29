module

public import Kondo.MeasurementUpper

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

theorem raw (hj : ∀ i j, J i j = J j i) (o : V → ℕ) (hg : 0 ≤ g) (u : ℝ)
    (ht : 0 < T) (hp : ∀ i, η i*η i = 1) (hs : 0 ≤ s) (h1 : s ≤ 1) (c : Bool) :
    let A := H o J g u
    let B := A-(2*T*s) • M η
    let y := trace (heat A T * selectQ V c * measured η s)
    partitionQ B T c ≤ y ∧ y ≤ Real.exp (g*s^2*(Fintype.card V:ℝ)/T)*partitionQ B T c := by
  intro A B y
  refine ⟨?_,upper hj o hg u ht hp hs h1 c⟩
  have hc : Commute A (selectQ V c) := (select_comm (charge_H o J g u) c).symm
  have h := lower (H_trans o J g u hj) hc ht (fun i => 2*s*value η i)
  have he : diagonal (fun i => 2*s*value η i) = (2*s) • M η := by
    rw [diag_M,← diagonal_smul]
    rfl
  rw [he,smul_smul,show T*(2*s) = 2*T*s by ring] at h
  exact h

theorem normalized (h0 : 0 < partitionQ A T c) (d : Config V → ℝ) :
    partitionQ A T c * gibbs A T c (diagonal d) =
      trace (heat A T * selectQ V c * diagonal d) := by
  have he : selectQ V c * diagonal d * selectQ V c = selectQ V c * diagonal d := by
    rw [Matrix.mul_assoc,(diagonal_comm c d).eq,← Matrix.mul_assoc,select_sq]
  change _ * (trace (_ * (selectQ V c * diagonal d * selectQ V c)) / _) = _
  rw [mul_div_cancel₀ _ h0.ne',he,Matrix.mul_assoc]

end Measurement

end Kondo
