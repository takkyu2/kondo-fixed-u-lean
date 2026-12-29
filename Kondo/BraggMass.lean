module

public import Kondo.BraggShift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

open Kondo.Cubic Kondo.DOS

variable {m : ℕ} {s : Finset (Cube m)} {d a g u T : ℝ}

def mass {m : ℕ} (ω : Op (Cube m) →ₗ[ℝ] ℝ) :=
  ω (M cubeColor * M cubeColor)/(Fintype.card (Cube m):ℝ)^2

theorem expand {V : Type} [Fintype V] [dv : DecidableEq V] (ω : Op V →ₗ[ℝ] ℝ) (η : V → ℝ) :
    ω (M η*M η) = ∑ j, ∑ i, η i*η j*zz ω i j := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  simp only [M,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    map_sum,map_smul,smul_eq_mul,zz,← mul_assoc]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [mul_comm (η j)]))

theorem mass_total (ω : Op (Cube m) →ₗ[ℝ] ℝ) :
    ω (M cubeColor*M cubeColor) = ∑ j, ∑ i, column ω j i :=
  expand ω cubeColor

theorem column_total (m : ℕ) (g u T : ℝ) (j k : Cube m) :
    ∑ i, column (state m g u T) j i = ∑ i, column (state m g u T) k i := by
  let x := k-j
  have he : k = j+x := by unfold x; abel
  conv_rhs =>
    rw [he,← Equiv.sum_comp (Equiv.addRight x) (column (state m g u T) (j+x))]
  simp only [Equiv.coe_addRight,column_shift]

theorem column_mean (m : ℕ) (g u T : ℝ) (j : Cube m) :
    τ (column (state m g u T) j) = mass (state m g u T) := by
  rw [mass,mass_total,sum_congr rfl (g:=fun _ => ∑ i, column (state m g u T) j i)
    (fun k _ => column_total m g u T k j),sum_const,card_univ,nsmul_eq_mul,τ]
  have hn := volume m
  field_simp

theorem column_free {ε R : ℝ} (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (hr : 0 < R) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, ∀ T : ℝ, 0 < T → T ≤ R → ∀ s : Finset (Cube m), N ≤ s.card →
      ∀ j, |(∑ i ∈ s, column (state m g u T) j i) - s.card * mass (state m g u T)| ≤ ε*s.card := by
  simpa only [contrast,column_mean] using uniform hg hu hb hr he

end Bragg

end Kondo
