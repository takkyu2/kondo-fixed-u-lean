module

public import Kondo.KuboAnchor
public import Kondo.KuboCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

open MeasureTheory

variable {I : Type} [Fintype I] [DecidableEq I] {A B X Y : Matrix I I ℝ}

theorem part (ha : Aᵀ = A) (hx : Xᵀ = X) {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    2*d*trace (exp A * (X*X)) - d^2/2*trace (exp A * comm (comm A X) X) ≤ integral A X X := by
  have he : pair A X X 0 = pair A X X 1 := by rw [left,right]
  have hj (s : ℝ) : 0 ≤ pair A (comm A (comm A X)) X s := by
    simpa only [← second ha,hx] using pair_nonneg ha (comm A X) s
  have hz (s : ℝ) : 0 ≤ pair A X X s := by simpa only [hx] using pair_nonneg ha X s
  have hu := both (pair_deriv A X X) (pair_deriv _ _ _) (pair_cont _ _ _) hj he hz hd
  rw [right,right,left,← trace_sub,← mul_sub] at hu
  exact hu

theorem sector {P : Matrix I I ℝ} (ha : Aᵀ = A) (ht : Pᵀ = P)
    (hp : P*A = A*P) (hs : P*P = P) (hx : P*X = X*P) (hy : Xᵀ = X)
    (T : ℝ) {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    let B := (-1/T) • A
    2*d*trace (exp B * (P*(X*X)*P)) -
      d^2/2*(trace (exp B * (P*comm X (comm A X)*P))/T) ≤ integral B X (P*X*P) := by
  have h₁ : ((-1/T) • A)ᵀ = (-1/T) • A := by rw [transpose_smul,ha]
  have h₂ : (P*X)ᵀ = P*X := by rw [transpose_mul,ht,hy,hx]
  have h₃ := part h₁ h₂ hd
  rw [product hs hx hx,double hp hs hx T,mul_smul_comm,trace_smul,smul_eq_mul,
    one_div,inv_mul_eq_div] at h₃
  dsimp only
  rw [twice (by rw [mul_smul_comm,hp,smul_mul_assoc]) hx]
  exact h₃

end Kubo

end Kondo
