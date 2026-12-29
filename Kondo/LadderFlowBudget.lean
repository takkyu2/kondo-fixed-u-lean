module

public import Kondo.LadderFlowScreen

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

def reserve (s l : ℝ) := 3/4 - Real.sqrt (Real.sqrt s)/4 + l/s/4

theorem reserve_cap (hs : 0 < s) (hl : l ≤ s) : reserve s l ≤ 1 := by
  unfold reserve
  linarith only [Real.sqrt_nonneg (Real.sqrt s),(div_le_one hs).mpr hl]

theorem reserve_room (hs : 0 < s) (hu : s ≤ 1) (hl : 0 < l) : 1/2 ≤ reserve s l := by
  have h : Real.sqrt (Real.sqrt s) ≤ 1 := by simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hu)
  unfold reserve
  linarith only [h,div_pos hl hs]

structure Funded (F : ℝ → Matrix I I ℝ) (W : I → Wire I M) (ψ : M → M → ℝ)
    (q δ s : ℝ) : Prop where
  price : ChargeMap ψ
  account : 0 < q
  pos : 0 < δ
  scale : 0 < s
  raw : Mass W (priceAt ψ q s) ((5/4)*δ*s)
  tagged : Mass (taggedW W) (priceAt ψ q s) (17/16*δ*s)
  low : ∀ l, 0 < l → l ≤ s →
    Mass (both (F l) W) (priceAt ψ q l) (δ*l*reserve s l)
  plain : ∀ l, 0 < l → l ≤ s →
    ‖F l * unmarked W * F l‖ ≤ δ/2^20*l*reserve s l
  commute : ∀ l, 0 < l → unmarked W * F l = F l * unmarked W

theorem Funded.feed (hw : Funded F W ψ q δ s) :
    Mass W (ticket (q*s)) ((5/4)*δ*s) :=
  hw.raw.lower (hw.price.bare hw.account hw.scale)

theorem Funded.single (hw : Funded F W ψ q δ s) (p : Screens F)
    (hl : 0 < l) : ‖unmarked W * F l‖ ≤ 2^3*δ*l := by
  have hs := hw.scale
  have hd := hw.pos
  have h₀ := hw.raw.unmarked (by positivity)
    (hw.price.fee hw.account hs) (price_nil _ _ _)
  refine p.extend hd h₀ ?_ hl
  intro x hx hx'
  rw [hw.commute x hx,← unmarked_both]
  exact ((hw.low x hx hx').le (mul_le_of_le_one_right
    (mul_pos hd hx).le (reserve_cap hs hx'))).unmarked
    (mul_pos hd hx).le (hw.price.fee hw.account hx) (price_nil _ _ _)

theorem Funded.cheap (hw : Funded F W ψ q δ s) (hl : 0 < l) (hs : l ≤ s) :
    Mass (taggedW W) (priceAt ψ q l) ((5/4)*δ*l) :=
  (hw.raw.tag_price hw.price hw.account hl hs).le
    (by have h := hw.scale; exact le_of_eq (by field_simp))

omit [Fintype I] in
theorem tagged_twice (W : I → Wire I M) : taggedW (taggedW W) = taggedW W := by
  funext i
  ext k
  simp only [taggedW,restrict_at]
  split <;> rfl

theorem Funded.discount (hw : Funded F W ψ q δ s) (hl : 0 < l) (hs : l ≤ s) :
    Mass (taggedW W) (priceAt ψ q l) (17/16*δ*l) := by
  have he := hw.tagged.tag_price hw.price hw.account hl hs
  rw [tagged_twice] at he
  have ht := hw.scale
  exact he.le (le_of_eq (by field_simp))

theorem Funded.right (hw : Funded F W ψ q δ s) (p : Screens F)
    (hl : 0 < l) (hs : l ≤ s) :
    Mass (onRight W (F l)) (priceAt ψ q l) (2^4*δ*l) := by
  have hd := hw.pos
  have hv := hw.price.fee hw.account hl
  have he : Mass (taggedW (onRight W (F l))) (priceAt ψ q l) ((5/4)*δ*l) := by
    rw [tagged_right]
    exact (hw.cheap hl hs).right_one hv (p.norm hl)
  exact (Mass.split hv (price_nil _ _ _) (show ‖unmarked (onRight W (F l))‖ ≤ 2^3*δ*l by
      rw [unmarked_right]; exact hw.single p hl) he).le (by linarith only [mul_pos hd hl])

theorem Funded.left (hw : Funded F W ψ q δ s) (p : Screens F)
    (hl : 0 < l) (hs : l ≤ s) :
    Mass (onLeft (F l) W) (priceAt ψ q l) (2^4*δ*l) := by
  have hd := hw.pos
  have hv := hw.price.fee hw.account hl
  have he : Mass (taggedW (onLeft (F l) W)) (priceAt ψ q l) ((5/4)*δ*l) := by
    rw [tagged_left]
    exact (hw.cheap hl hs).left_one hv (by positivity) (p.norm hl)
  exact (Mass.split hv (price_nil _ _ _) (show ‖unmarked (onLeft (F l) W)‖ ≤ 2^3*δ*l by
      rw [unmarked_left,← hw.commute l hl]; exact hw.single p hl) he).le
    (by linarith only [mul_pos hd hl])

end Reduction

end Kondo
