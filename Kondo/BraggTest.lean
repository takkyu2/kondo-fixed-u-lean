module

public import Kondo.BraggStatic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

open Kondo.Flow

theorem test_mixed {V : Type} [Fintype V] {A : Op V} {o : V → ℕ}
    {η : V → ℝ} {J : V → V → ℝ}
    (h : Slab.thermal o J η A a T) (f : V → ℝ) (j : V) :
    let ω := gibbs A T false
    (∑ i, (∑ k, J i k^2 * (f i-f k)) * (η i * ω (Slab.slab A o a i * atSite j locZ)))^2 ≤
      (1/(2*a)+48*a)*((∑ i, ∑ k, (J i k * (f i-f k))^2)/2)*
        (dirichlet A ω (atSite j locZ)+2*T*ω (atSite j locZ^2)) := by
  intro ω
  have he := (h f (atSite j locZ) (by rw [lift_transpose,z_trans])).2
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,Nat.cast_ofNat] at he
  simp only [mul_left_comm _ (η _ : ℝ)]
  simp only [mul_assoc] at he ⊢
  exact he

theorem applied {V : Type} [Fintype V] {o : V → ℕ}
    {η : V → ℝ} {J : V → V → ℝ} (hw : State (gibbs (H o J g u) T false))
    (h : Slab.thermal o J η (H o J g u) a T) (hg : 0 ≤ g) (ha : 0 < a) (f : V → ℝ) (j : V) :
    (∑ i, (∑ k, J i k^2 * (f i-f k)) * reading o J η g u T a j i)^2 ≤
      (1/(2*a)+48*a)*((∑ i, ∑ k, (J i k * (f i-f k))^2)/2)*(g/4+T/2) := by
  exact (test_mixed h f j).trans
    (mul_le_mul_of_nonneg_left (z_test hw o J hg u T j) (by positivity))

end Bragg

end Kondo
