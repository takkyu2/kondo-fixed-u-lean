module

public import Kondo.TerminalSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M : Type} {dt q s δ r T b a : ℝ}
  {C : I → I → ℝ} {V : I → Poly I M} {G : List M → List I → ℝ}
  {W : I → Wire I M} {d : I → I → ℝ} {m : List M} {Y : List I}
  {i : I} {F : ℝ → Matrix I I ℝ} {B A : Matrix I I ℝ}

/-- The exceptional discount is needed only for a single field with marks.
The final mark is the first one attached to the spin observable. -/
structure MarkTests (ψ : M → M → ℝ) (q s : ℝ) (L : Key I M → ℝ) : Prop where
  many : ∀ k, sector 1 k → |L k| ≤ unitCost 4 (highPrice s) k
  one : ∀ m, m ≠ [] → ∀ i, |L (m,[i])| ≤
    highPrice s * 4^m.length * (spinScale q s + 2 * collision ψ m)

variable {ψ : M → M → ℝ} {L : Key I M → ℝ}

theorem MarkTests.many_le (h : MarkTests ψ q s L) (hv : Level V d q δ s)
    (hq : 4 ≤ q*s) (i : I) :
    |evalF (rest V i) L| ≤ δ / 2^78 * s^2 * amp s := by
  have hs := hv.scale
  have hd := hv.pos
  refine (evalF_abs _ (w:=legCost (q*s) (highPrice s) (d i)) ?_).trans
    ((hv.many i).trans ?_)
  · intro k hk
    refine (h.many k (rest_odd hv.odd i k hk)).trans ?_
    unfold legCost unitCost
    have ha : 0 ≤ highPrice s := mul_nonneg (by norm_num) (amp_pos hs).le
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq _) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (reach_nn _ _)))
  rw [size_amp _ s]
  have hu : Real.sqrt (Real.sqrt s) ≤ 1 := by simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hv.unit)
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ δ*s^2*amp s from
    mul_nonneg (by positivity) (amp_pos hs).le),mul_pos (mul_pos hd (sq_pos_of_pos hs)) (amp_pos hs)]

theorem MarkTests.one_le [Fintype I] (h : MarkTests ψ q s L) (hw : Funded F W ψ q δ s)
    (hq : 16 ≤ q*s) (i : I) :
    |evalF (embedWire (taggedW W i)) L| ≤ 1088*δ*(spinScale q s + 8/q)/q*amp s := by
  have hs := hw.scale
  have ha := amp_pos hs
  have hq₀ := hw.account
  have ht : 0 < 4/q := by positivity
  have hu : 4/q ≤ s := (div_le_iff₀ hq₀).mpr (by linarith only [hq])
  have he := hw.discount ht hu
  have hp₀ := spinScale_pos (q:=q) hs
  rw [embed_eval]
  refine (evalF_abs _ (w:=fun k => highPrice s*(spinScale q s + 8/q)*fees (priceAt ψ q (4/q)) k) ?_).trans ?_
  · intro k hk
    have hn : k.1 ≠ [] := by
      intro hx
      apply Finsupp.mem_support_iff.mp hk
      simp [taggedW,restrict_at,hx]
    refine (h.one _ hn _).trans ?_
    have hp : 0 < highPrice s := by unfold highPrice;positivity
    have hc := hw.price.pos k.1
    rw [fees,priceAt,ticket]
    rw [mul_div_cancel₀ _ hq₀.ne',← mul_assoc,mul_right_comm (highPrice s) (spinScale q s + 8/q),
      mul_assoc _ (spinScale q s + 8/q)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    field_simp
    nlinarith only [hq₀,mul_nonneg (mul_pos hq₀ hp₀).le hc]
  rw [budgetF_mul]
  exact (mul_le_mul_of_nonneg_left (he i)
    (by unfold highPrice; positivity : 0 ≤ highPrice s*(spinScale q s + 8/q))).trans_eq (by unfold highPrice;field_simp;ring)

end Reduction

end Kondo
