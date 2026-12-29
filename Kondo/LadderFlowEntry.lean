module

public import Kondo.LadderFlowReal
public import Kondo.LadderFlowNumbers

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

theorem Funded.direct (p : Funded F W ψ q δ s) :
    ‖unmarked W * (F s * F s)‖ ≤ δ/2^20*s := by
  have ht := p.scale
  have hu := (p.plain _ ht le_rfl).trans (mul_le_of_le_one_right
    (by have := p.pos; positivity) (reserve_cap ht le_rfl))
  rwa [← p.commute _ ht,mul_assoc] at hu

theorem Funded.direct_left (p : Funded F W ψ q δ s) :
    ‖F s * F s * unmarked W‖ ≤ δ/2^20*s := by
  rw [mul_assoc,← p.commute _ p.scale,← mul_assoc,← p.commute _ p.scale,mul_assoc]
  exact p.direct

theorem Funded.enter (p : Funded F W ψ q δ s) (hf : Screens F) :
    Mass (both (F s*F s) W) (priceAt ψ q s) (δ*s) := by
  have ht := p.scale
  have hδ := p.pos
  have he : both (F s*F s) W = both (F s) (both (F s) W) := by
    apply section_ext
    intro m
    simp only [section_both,mul_assoc]
  rw [he]
  exact (((p.low _ ht le_rfl).le (mul_le_of_le_one_right (mul_pos hδ ht).le
    (reserve_cap ht le_rfl))).both (p.price.fee p.account ht)
    (mul_pos hδ ht).le (hf.norm ht))

omit [Fintype I] in
theorem zero_line (W : I → Wire I M) (h : ∀ i j, W i ([],j) = 0) : unmarked W = 0 := by
  ext i j
  exact h _ _

theorem zero_entry (h : ChargeMap ψ) (hq : 0 < q) (hd : 0 < δ)
    (hw : Mass W (priceAt ψ q 1) (δ/2)) (he : unmarked W = 0)
    (hf : Screens F) : Funded F W ψ q δ 1 := by
  refine ⟨h,hq,hd,zero_lt_one,hw.le (by linarith),?_,?_,?_,by simp [he]⟩
  · exact (hw.restrict (h.fee hq zero_lt_one) (· ≠ [])).le (by linarith)
  swap
  · intro l hl hs
    rw [he,mul_zero,zero_mul,norm_zero]
    exact mul_nonneg (by positivity) ((by norm_num : (0:ℝ) ≤ 1/2).trans (reserve_room zero_lt_one le_rfl hl))
  intro l hl hs
  have hu := hw.tag_price h hq hl hs
  have hx : plainW W = 0 := by
    funext i
    ext k
    rw [plainW,restrict_at,Pi.zero_apply,Finsupp.zero_apply]
    split
    next hn =>
      have hh : W i ([],k.2) = 0 := congrArg (fun A : Matrix I I ℝ => A i k.2) he
      simpa [← hn] using hh
    rfl
  rw [show taggedW W = W by simpa [hx] using wire_parts W] at hu
  refine (hu.both (h.fee hq hl) (by positivity) (hf.norm hl)).le ?_
  have hr := reserve_room (s:=1) zero_lt_one le_rfl hl
  linarith only [mul_le_mul_of_nonneg_left hr (mul_pos hd hl).le]

end Reduction

end Kondo
