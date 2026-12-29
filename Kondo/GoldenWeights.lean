module

public import Kondo.InfoOne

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

/-- The two spectral bases and a diagonal probe. -/
theorem row (hr : R * Rᵀ = 1) (U : Matrix I I ℝ) (d p : I → ℝ) :
    (∑ i, ∑ j, p i * (jointMat U R d i j)^2) = ∑ x, gram U p x x * d x^2 := by
  simp only [joint_transpose U R d]
  rw [sum_comm]
  exact Info.weighted hr U d p

theorem linear (hr : R * Rᵀ = 1) (U : Matrix I I ℝ) (d p : I → ℝ) :
    (∑ i, ∑ j, 2*(p i * (Uᵀ * R) i j) * jointMat U R d i j) =
      ∑ x, 2*gram U p x x*d x := by
  have ha (i j : I) :
      jointMat U R (fun x => 1 + d x) i j = (Uᵀ * R) i j + jointMat U R d i j := by
    rw [jointMat_eq,jointMat_eq,Matrix.mul_apply]
    simp only [transpose_apply,mul_add,mul_one,add_mul,sum_add_distrib]
  have hb : jointMat U R (fun _ => 1) = Uᵀ * R := by rw [jointMat,diagonal_one,mul_one]
  have h := row hr U (fun x => 1 + d x) p
  have h0 := row hr U (fun _ => 1) p
  rw [hb] at h0
  have hx := row hr U d p
  have he (a b c : ℝ) : a*(b+c)^2 = a*b^2 + 2*(a*b)*c + a*c^2 := by ring
  simp only [ha,he,sum_add_distrib,one_pow,mul_one] at h h0
  linarith only [h,h0,hx]

theorem total (hr : R * Rᵀ = 1) (U : Matrix I I ℝ) (p : I → ℝ) :
    (∑ i, ∑ j, p i * ((Uᵀ * R) i j)^2) = ∑ x, gram U p x x := by
  simpa only [jointMat,diagonal_one,mul_one,one_pow] using row hr U (fun _ => 1) p

end Golden

end Kondo
