module

public import Kondo.MarchReach

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I : Type} [Fintype I] [DecidableEq I]
  {F : ℝ → Matrix I I ℝ} {C W H A B : Matrix I I ℝ}
  {x y : I → ℝ} {a c s t b l M δ : ℝ}

/-- A family of windows increasing with the parameter. Each feedback
operator need only be small between separated frequency cuts. -/
structure Windows (F : ℝ → Matrix I I ℝ) (H : Matrix I I ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  bound : ∀ t, 0 < t → ‖F t‖ ≤ 2
  start : ∃ c, 0 ≤ c ∧ ∀ t, 0 < t → t ≤ b → ‖F t‖ ≤ c*t
  commute : ∀ t, 0 < t → F t * H = H * F t
  mutual_comm : ∀ s t, 0 < s → 0 < t → F s * F t = F t * F s
  shift : ∀ t, 0 < t → F t =
    (1/16:ℝ) • F (4*t) + (15/16:ℝ) • (F t * F (4*t))
  middle : ∀ t, 0 < t → t ≤ b → ‖F t * H * (1-F (t/64))‖ ≤ 1/64
  last : ‖H * (1-F (b/64))‖ ≤ 1/64

theorem window_identity (he : x = y + H *ᵥ x) (ha : A * H = H * A) :
    x = y + A *ᵥ (x-y) + (H * (1-A)) *ᵥ x := by
  rw [show x-y = H *ᵥ x by exact sub_eq_of_eq_add' he]
  rw [mulVec_mulVec,ha,mul_sub,mul_one,sub_mulVec]
  exact he.trans (by abel)

theorem window_product (he : x = y + H *ᵥ x) (ha : A * H = H * A)
    (hb : B * H = H * B) (hk : B * A = A * B) (D : Matrix I I ℝ) :
    (D*B) *ᵥ x = (D*B) *ᵥ y + (D*B) *ᵥ (A *ᵥ (x-y)) +
      (D * H * (1-A)) *ᵥ (B *ᵥ x) := by
  have h : B * (H * (1-A)) = H * (1-A) * B := by
    rw [← mul_assoc,hb,mul_assoc,show B * (1-A) = (1-A) * B by
      rw [mul_sub,mul_one,sub_mul,one_mul,hk],← mul_assoc]
  conv_lhs => rw [window_identity he ha]
  rw [mulVec_add,mulVec_add,show (D*B) *ᵥ ((H * (1-A)) *ᵥ x) = (D*B*(H*(1-A))) *ᵥ x by rw [mulVec_mulVec],mul_assoc D B (H * (1-A)),
    h,← mul_assoc D,← mul_assoc D]
  simp only [mulVec_mulVec]

theorem mv_le (h : ‖A‖ ≤ a) (k : ‖x‖ ≤ c) : ‖A *ᵥ x‖ ≤ a*c :=
  (Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

end Reduction

end Kondo
