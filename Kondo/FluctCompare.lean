module

public import Kondo.FluctBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluct

open OrderingField Thermo Reduction.SectorField Tiling

variable {V : Type} [Fintype V] {A B D : Op V} {c : Bool} {T : ℝ}

variable {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {a g u h s : ℝ}

theorem test [dv : DecidableEq V] (hj : ∀ i j, J i j = J j i) (hp : ∀ i, η i*η i = 1)
    (hg : 0 ≤ g) (ht : 0 < T) (ha : 0 ≤ a)
    (hA : 0 < partitionQ (H o J g u) T c)
    (hB : 0 < partitionQ (H o J g u - h • M η) T c) :
    let A := H o J g u
    let n := (Fintype.card V:ℝ)
    let b := gibbs A T c (M η*M η)/n^2
    h*(2*a*n⁻¹*gibbs A T c (M η*M η)) ≤
      (a^2+b)*(energyQ A T c - energyQ (A-h • M η) T c) +
      g/4*n⁻¹^2*n + T*(a+1/4-b) := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  have htA := H_trans o J g u hj
  have htB : (H o J g u - h • M η)ᵀ = H o J g u - h • M η := by
    rw [transpose_sub,htA,transpose_smul,OrderingField.trans]
  have ha' := active htA hA
  have hb' := active htB hB
  let n := (Fintype.card V:ℝ)
  have he := signed htA htB ht (charge_H o J g u) hA hB
    (linear_trans η a n⁻¹) (linear_comm η a n⁻¹)
  have hf := linear_bound hb' hp ha
  have hc := linear_cost ha' hp hj hg o u a n⁻¹
  obtain ⟨hz,hx⟩ := gain o J g u T c η a n⁻¹ ha'
  rw [Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,hz,hx] at he
  dsimp only [n] at he hf hc ⊢
  simp only [inv_pow,div_eq_mul_inv] at he hc ⊢
  linarith only [he,hc,mul_le_mul_of_nonneg_left hf ht.le]

end Fluct

end Kondo
