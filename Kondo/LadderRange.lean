module

public import Kondo.LadderPlain
public import Kondo.LadderSplit
public import Kondo.LadderThin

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

theorem Localized.raise (h : Localized P d q p a) (hh : a ≤ b) :
    Localized P d q p b := fun i => (h i).trans hh

theorem Lines.raise (h : Lines W d q a) (hh : a ≤ b) : Lines W d q b :=
  fun i => (h i).trans hh

theorem Lines.lower (h : Lines W d q a) (hd : Travel d)
    (hr : 0 ≤ r) (hqr : r ≤ q) : Lines W d r a := by
  intro i
  refine le_trans ?_ (h i)
  apply budgetF_mono
  intro k _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hqr _)
    (add_nonneg zero_le_one (hd.nn _ _))

theorem Lines.tighten (h : Lines W d q a) (hr : 0 ≤ r)
    (hraw : Mass W (ticket q) b) (hq : 0 < q) :
    Lines W (fun i j => r*d i j) q (b+r*a) := by
  intro i
  refine le_trans ?_ (add_le_add (hraw i) (mul_le_mul_of_nonneg_left (h i) hr))
  rw [← budgetF_mul,budgetF,budgetF,budgetF,Finsupp.sum,Finsupp.sum,Finsupp.sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  simp only [fees,wireCost,ticket]
  linarith only [mul_nonneg (mul_nonneg (abs_nonneg (W i k)) hr)
    (pow_nonneg hq.le k.1.length)]

theorem Mass.tag_price (h : ChargeMap ψ) (hq : 0 < q)
    (hl : 0 < l) (hs : l ≤ s) (hW : Mass W (priceAt ψ q s) a) :
    Mass (taggedW W) (priceAt ψ q l) (l/s*a) :=
  hW.tagged (h.fee hq (hl.trans_le hs)) (div_pos hl (hl.trans_le hs)).le (price_lo h hq hl hs)

theorem Mass.tag_source (h : ChargeMap ψ) (hq : 0 < q) (hl : 0 < l)
    (hs : 2*l ≤ s) (hu : s ≤ 1) (hW : Mass W (ticket (q*s)) a) :
    Mass (taggedW W) (priceAt ψ q l) (3*l/s^2*a) := by
  have hs' : 0 < s := by linarith
  exact hW.tagged (fun _ => by unfold ticket; positivity) (by positivity)
    (marked_price h hq hl hs hu)

end Reduction

end Kondo
