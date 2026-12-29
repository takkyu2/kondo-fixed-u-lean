module

public import Kondo.LadderFlowBudget
public import Kondo.LadderToll

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable {ψ : M → M → ℝ} {l : ℝ}
variable [Fintype I]
variable {F : ℝ → Matrix I I ℝ} {δ : ℝ}

theorem Mass.absorb (hw : ∀ m, 0 ≤ w m)
    (h : ∀ b, 0 ≤ b → Mass W w b → Mass W w ((a+b)/2)) : Mass W w a := by
  intro i
  let f (x : I) := budgetF (W x) (fees w)
  obtain ⟨k,_,hk⟩ := exists_max_image univ f ⟨i,mem_univ i⟩
  have he : f k ≤ (a+f k)/2 := h _ (budgetF_nn _ fun _ => hw _)
    (fun j => hk j (mem_univ j)) k
  exact (hk i (mem_univ i)).trans (by linarith)

theorem small_return (hd : 0 < δ) (hδ : δ ≤ 1/2^29)
    (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 < l) (hb : 0 ≤ b) :
    2^26/s * b * ((5/4)*δ*s) + 2^12*δ*s*l/s*((5/4)*δ*s) ≤
      b/2 + δ*l/64 := by
  rw [show 2^26/s * b * ((5/4)*δ*s) = (5/4)*2^26*δ*b by field_simp,
    show 2^12*δ*s*l/s*((5/4)*δ*s) = (5/4)*2^12*(δ*l)*(δ*s) by field_simp]
  apply add_le_add
  · linarith only [hb,mul_le_mul_of_nonneg_right hδ hb]
  have h := (mul_le_of_le_one_right hd.le hs').trans hδ
  linarith only [mul_pos hd hl,mul_le_mul_of_nonneg_left h (mul_pos hd hl).le]

theorem sharp_return (hd : 0 < δ) (hδ : δ ≤ 1/2^29)
    (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 < l) :
    2^26/s * (2^6*δ*l) * (2^4*δ*l) + 2^12*δ*s*l/s*((5/4)*δ*s) ≤
      δ*l*(2^13*(l/s) + Real.sqrt (Real.sqrt s)/32) := by
  rw [show 2^26/s * (2^6*δ*l) * (2^4*δ*l) = 2^36*δ*(δ*l*(l/s)) by field_simp,
    show 2^12*δ*s*l/s*((5/4)*δ*s) = (5/4)*2^12*δ*(δ*l*s) by field_simp,mul_add]
  have hp : 0 < δ*l*(l/s) := by positivity
  have hx : 0 < δ*l*s := by positivity
  have hv : s ≤ Real.sqrt (Real.sqrt s) := by
    have he : s ≤ Real.sqrt s := le_of_sq_le_sq
      (by rw [Real.sq_sqrt hs.le,sq];exact mul_le_of_le_one_right hs.le hs') (Real.sqrt_nonneg _)
    exact he.trans (Real.sqrt_le_sqrt he)
  linarith only [hp,hx,mul_le_mul_of_nonneg_left hδ hp.le,mul_le_mul_of_nonneg_left hδ hx.le,
    mul_le_mul_of_nonneg_left hv (mul_pos hd hl).le]

end Reduction

end Kondo
