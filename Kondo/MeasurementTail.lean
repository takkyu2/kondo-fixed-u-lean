module

public import Kondo.MeasurementBox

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
variable {a b d : ℝ} {θ : ℕ → ℝ}

def event (a : ℝ) (m : ℕ) := diagonal (fun x : Config (Cube m) =>
  if a*(Fintype.card (Cube m):ℝ) ≤ value cubeColor x then (1:ℝ) else 0)

def tail (g u T a : ℝ) (c : Bool) (m : ℕ) :=
  gibbs (H (ordering _) (cubeJ m) g u) T c (event a m)

theorem active (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (c : Bool) (m : ℕ) :
    State (gibbs (H (ordering _) (cubeJ m) g u) T c) :=
  Fluct.active (H_trans _ _ _ _ cube_symm) (Fluct.zero_pos hg hu ht c m)

theorem probability (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (a : ℝ) (c : Bool) (m : ℕ) :
    tail g u T a c m ∈ Set.Icc (0:ℝ) 1 := by
  have hw := active hg hu ht c m
  refine ⟨diag_nonneg hw (fun _ => ?_),?_⟩
  · split <;> norm_num
  refine le_trans (diag_le hw ?_) (diag_const hw 1).le
  intro x
  split <;> norm_num

theorem large (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (hs : 0 ≤ s)
    (a : ℝ) (c : Bool) (m : ℕ) :
    Real.exp (2*s*a*(Fintype.card (Cube m):ℝ)) * tail g u T a c m ≤ moment g u T s c m := by
  unfold tail event moment measured
  rw [← smul_eq_mul,← map_smul,← diagonal_smul]
  apply diag_le (active hg hu ht c m)
  intro x
  rw [Pi.smul_apply,smul_eq_mul]
  split
  · rename_i h
    rw [mul_one,Real.exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [mul_zero]
  exact (Real.exp_pos _).le

end Measurement

end Kondo
