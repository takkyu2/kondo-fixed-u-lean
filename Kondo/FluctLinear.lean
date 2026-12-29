module

public import Kondo.FluctReflect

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

def linear (η : V → ℝ) (a s : ℝ) := a • (1 : Op V) + s • M η

theorem linear_trans (η : V → ℝ) (a s : ℝ) : (linear η a s)ᵀ = linear η a s := by
  rw [linear,transpose_add,transpose_smul,transpose_smul,OrderingField.trans,transpose_one]

theorem linear_comm (η : V → ℝ) (a s : ℝ) :
    totalQ V * linear η a s = linear η a s * totalQ V := by
  rw [linear,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    M_Q,mul_one,one_mul]

theorem linear_cost {ω : Op V →ₗ[ℝ] ℝ} (hw : State ω) (hp : ∀ i, η i*η i = 1)
    (hj : ∀ i j, J i j = J j i) (hg : 0 ≤ g) (o : V → ℕ) (u a s : ℝ) :
    let D := linear η a s
    let A := H o J g u
    ω (D*A*D) - ω (D*D*A) ≤ (s^2/2)*(g/2*(Fintype.card V:ℝ)) := by
  apply le_trans _ (OrderingField.cost hw hp hj hg o u s)
  let A := H o J g u
  have he := hw.2.1 (A * M η)
  rw [transpose_mul,show Aᵀ=A from H_trans _ _ _ _ hj,OrderingField.trans] at he
  dsimp only [linear,A] at he ⊢
  simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    smul_eq_mul]
  linarith only [congrArg (fun x => (a-1)*s*x) he]

end Fluct

end Kondo
