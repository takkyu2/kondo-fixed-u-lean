module

public import Kondo.LadderFlowWeight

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
variable [Fintype M] {J : Matrix I I ℝ}

theorem Solved.spill (k : Solved dt C U d q δ s V P Q) :
    Lines (cables P) d (q*s) (δ/2^78*s^2*Real.sqrt (Real.sqrt s)) := by
  have h := k.level
  have hs := h.scale
  have hd := h.pos
  have ha := amp_pos hs
  have hp : 0 < lowPrice s := by unfold lowPrice; positivity
  refine (k.source.cables h.hd (mul_pos h.account hs) hp).raise ?_
  rw [size_amp _ s,lowPrice]
  field_simp
  norm_num

theorem Solved.traces (k : Solved dt C U d q δ s V P Q) (h : ChargeMap ψ) (hl : 0 < l) (hs : l ≤ descend s) :
    Mass (taggedW (cables P)) (priceAt ψ q l) (δ*l*Real.sqrt (Real.sqrt s)/256) := by
  have h₁ := k.level
  have ht := h₁.scale
  have hd := h₁.pos
  have hx := k.spill.mass h₁.hd (mul_pos h₁.account ht)
  refine (hx.tag_source h h₁.account hl (half_descend ht hs) h₁.unit).le ?_
  field_simp
  norm_num

theorem Solved.ink (k : Solved dt C U d q δ s V P Q) (h : ChargeMap ψ) :
    Mass (cables P) (priceAt ψ q (descend s)) (δ*descend s/32) := by
  have h₁ := k.level
  have ht := h₁.scale
  have hd := h₁.pos
  have hl := descend_pos ht
  have hx := k.spill.mass h₁.hd (mul_pos h₁.account ht)
  have hq := h₁.account
  have hu := hx.unmarked (by positivity) (fun _ => by unfold ticket; positivity) (by
    simp [ticket])
  refine (Mass.split (h.fee h₁.account hl) (price_nil _ _ _) hu
    (k.traces h hl le_rfl)).le ?_
  have hn : Real.sqrt (Real.sqrt s) ≤ 1 := by simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h₁.unit)
  have h₂ : s*Real.sqrt (Real.sqrt s) ≤ 1 := (mul_le_of_le_one_right ht.le hn).trans h₁.unit
  unfold descend
  linarith only [mul_le_mul_of_nonneg_left hn (mul_pos hd ht).le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos hd ht).le,mul_pos hd ht]

theorem Solved.drain (k : Solved dt C U d q δ s V P Q) (h : ChargeMap ψ) (hf : Screens F)
    (hl : 0 < l) (hs : l ≤ descend s)
    (hu : ‖unmarked (cables P)*F l‖ ≤ δ/2^20*l*Real.sqrt (Real.sqrt s)/256) :
    Mass (onRight (cables P) (F l)) (priceAt ψ q l) (δ*l*Real.sqrt (Real.sqrt s)/64) := by
  have h₁ := k.level
  have hv := h.fee h₁.account hl
  have ht := (k.traces h hl hs).right_one hv (hf.norm hl)
  rw [← tagged_right] at ht
  rw [← unmarked_right] at hu
  exact (Mass.split hv (price_nil _ _ _) hu ht).le
    (by linarith only [mul_nonneg (mul_pos h₁.pos hl).le (Real.sqrt_nonneg (Real.sqrt s))])

end Reduction

end Kondo
