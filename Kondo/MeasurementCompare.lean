module

public import Kondo.MeasurementInsert
public import Kondo.SquareSelect

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Measurement

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B X : Op V} {g u T t h s r : ℝ} {c : Bool} {m : ℕ}
variable {a b d : ℝ} {θ : ℕ → ℝ}

theorem compare (ha' : Aᵀ = A) (ht : 0 < T)
    (hp : 0 < partitionQ A T true) (hq : 0 < partitionQ A T false)
    (h3 : partitionQ A T false ≤ (Fintype.card V+1:ℝ)*partitionQ A T true)
    {d : Config V → ℝ} (hw : ∀ x, 0 ≤ d x)
    (h1 : trace (heat A T * diagonal d) ≤
      (Fintype.card V+1:ℝ) * trace (heat A T * diagonal d * selectQ V true)) :
    let X := diagonal d
    let b := (Fintype.card V+1:ℝ)
    gibbs A T false X ≤ b*gibbs A T true X ∧
      gibbs A T true X ≤ b*gibbs A T false X := by
  intro X b
  have h2 := trace_le ha' ht
  have ha := Fluct.active ha' hq
  have h4 : gibbs A T false (selectQ _ true * X * selectQ _ true) ≤ gibbs A T false X :=
    Fluctuation.select_le ha true hw
  have h5 : 0 ≤ gibbs A T true X := diag_nonneg (Fluct.active ha' hp) hw
  have h6 : 0 ≤ gibbs A T false X := diag_nonneg ha hw
  have hc : Commute X (selectQ V true) := diagonal_comm true _
  have he : trace (heat A T * X * selectQ _ true) = partitionQ A T true * gibbs A T true X := by
    rw [Matrix.mul_assoc,hc.eq,← Matrix.mul_assoc]
    exact (normalized hp _).symm
  constructor
  · apply le_of_mul_le_mul_left _ hq
    change trace (heat A T*X) ≤ b*trace (heat A T*X*selectQ _ true) at h1
    rw [he,Warm.mean hq] at h1
    exact h1.trans (by
      rw [mul_left_comm (partitionQ A T false) b]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h5) (by unfold b; positivity))
  apply le_of_mul_le_mul_left _ hp
  have hz := mul_le_mul_of_nonneg_left h4 hq.le
  rw [← Warm.mean hq,show heat A T * (selectQ _ true * X * selectQ _ true) =
    heat A T * X * selectQ _ true by
      rw [← hc.eq,Matrix.mul_assoc X,select_sq,Matrix.mul_assoc],he] at hz
  exact hz.trans (by
    rw [← mul_assoc,mul_comm _ b]
    exact mul_le_mul_of_nonneg_right h3 h6)

theorem sandwich (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (m : ℕ)
    (f : Cube m → ℝ) {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) :
    let A := H (ordering _) (cubeJ m) g u
    let X := spin_test f w
    let b := (Fintype.card (Cube m)+1:ℝ)
    gibbs A T false X ≤ b*gibbs A T true X ∧
      gibbs A T true X ≤ b*gibbs A T false X := by
  exact compare (H_trans _ _ _ _ cube_symm) ht (Fluct.zero_pos hg hu ht true m)
    (Fluct.zero_pos hg hu ht false m) (cube_thermal_sign m g u T hg hu ht).1
    (fun x => hw (value f x)) (conditioned (ordering_injective _) cube_symm (cube_bip m)
      hg hu ht f hw)

end Measurement

end Kondo
