module

public import Kondo.MeasurementCompare

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Lieb

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y : Op V} {g u T a b t p q d : ℝ}

abbrev Probe (V : Type) [Fintype V] := Op V →ₗ[ℝ] ℝ

def Test (φ : Probe V) (a : ℝ) :=
  ∀ {X : Op V} {b : ℝ}, Cap X b → |φ X| ≤ a*b

theorem Test.left {φ : Probe V} (hf : Test φ a) (hy : Cap Y b) :
    Test (φ.comp (LinearMap.mulLeft ℝ Y)) (a*b) := by
  intro X k hx
  simpa only [LinearMap.comp_apply,LinearMap.mulLeft_apply,mul_assoc] using hf (hy.mul hx)

theorem Test.right {φ : Probe V} (hf : Test φ a) (hy : Cap Y b) :
    Test (φ.comp (LinearMap.mulRight ℝ Y)) (a*b) := by
  intro X k hx
  simpa only [LinearMap.comp_apply,LinearMap.mulRight_apply,mul_assoc,mul_comm k] using hf (hx.mul hy)

def bilinear (x y : Config V → ℝ) : Probe V where
  toFun X := x ⬝ᵥ (X *ᵥ y)
  map_add' X Y := by rw [add_mulVec,dotProduct_add]
  map_smul' t X := by simp [smul_mulVec,dotProduct_smul]

theorem test_bilinear (x y : Config V → ℝ) :
    Test (bilinear x y) (size x * size y) := by
  intro X b hx
  refine (dot_le x (X *ᵥ y)).trans ?_
  rw [mul_assoc,mul_comm (size y)]
  exact mul_le_mul_of_nonneg_left (hx.2 y) (nonneg _)

theorem from_tests (ha : 0 ≤ a)
    (h : ∀ (φ : Probe V) (q : ℝ), 0 ≤ q → Test φ q → |φ X| ≤ a*q) : Cap X a := by
  refine ⟨ha,fun y => ?_⟩
  have hh := h _ _ (mul_nonneg (nonneg _) (nonneg _)) (test_bilinear (X *ᵥ y) y)
  change |(X *ᵥ y) ⬝ᵥ (X *ᵥ y)| ≤ _ at hh
  rw [dot_sq,abs_of_nonneg (sq_nonneg _)] at hh
  rcases (nonneg (X *ᵥ y)).eq_or_lt with he|he
  · rw [← he]
    exact mul_nonneg ha (nonneg _)
  apply le_of_mul_le_mul_left _ he
  linarith

theorem transpose (hx : Cap X a) : Cap Xᵀ a := by
  refine ⟨hx.1,fun y => ?_⟩
  let z := Xᵀ *ᵥ y
  have hh := test_bilinear y z hx
  change |y ⬝ᵥ (X *ᵥ z)| ≤ _ at hh
  rw [dotProduct_mulVec,← mulVec_transpose,show Xᵀ *ᵥ y = z from rfl,
    dot_sq,abs_of_nonneg (sq_nonneg _)] at hh
  change size z ≤ _
  rcases (nonneg z).eq_or_lt with he|he
  · rw [← he]
    exact mul_nonneg hx.1 (nonneg _)
  apply le_of_mul_le_mul_left _ he
  linarith

end Lieb

end Kondo
