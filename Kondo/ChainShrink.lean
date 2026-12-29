module

public import Kondo.ChainLink
public import Kondo.RateScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

open Kondo.Mesh

variable {I M L D : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b c h p q r s t u v : ℝ} {m : List M} {i j : I}
  {C U H : I → I → ℝ} {J V P Q R N : I → Poly I M} {G : Input I M}
  {dt : ℝ} {X Y : Poly I M} {k : Key I M}
variable {W Z : I → Wire I M} {w : Wire I M}

theorem reprice_cost {d' : I → I → ℝ} (hd : ∀ i j, d' i j ≤ d i j)
    (hq : 0 < q) (hq' : 0 ≤ r) (hr : r ≤ q) (hp : 0 < p)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (i : I) {n : ℕ} (hk : n ≤ k.2.length) :
    legCost r (a*p) (d' i) k ≤ a^n * legCost q p (d i) k := by
  have he : reach (d' i) k.2 ≤ reach (d i) k.2 :=
    reach_le (reach_nn _ _) (fun j hj => (hd i j).trans (in_reach _ hj))
  have ht := pow_le_pow_of_le_one ha ha' hk
  simp only [legCost,unitCost,mul_pow]
  calc
    _ ≤ q^k.1.length*(a^n*p^k.2.length)*(1+reach (d i) k.2) := by
      have hf := reach_nn (d' i) k.2
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_left₀ hq' hr _) (mul_le_mul_of_nonneg_right ht
          (by positivity)) (by positivity) (by positivity))
        (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

theorem reprice {d' : I → I → ℝ} (hd : ∀ i j, d' i j ≤ d i j)
    (hq : 0 < q) (hq' : 0 ≤ r) (hr : r ≤ q) (hp : 0 < p)
    (ha : 0 ≤ a) (ha' : a ≤ 1) {n : ℕ}
    (hl : ∀ i k, k ∈ (P i).support → n ≤ k.2.length)
    (hb : Localized P d q p b) : Localized P d' r (a*p) (a^n*b) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb i) (pow_nonneg ha _))
  rw [← budgetF_mul]
  exact budgetF_mono _ fun k hk => reprice_cost hd hq hq' hr hp ha ha' i (hl i k hk)

theorem shrink_rest {d' : I → I → ℝ} (hd : ∀ i j, d' i j ≤ d i j)
    (hs : 0 < s) (hq : 0 < q) (hh : 0 ≤ h) (ho : ∀ i, InSector 1 (P i))
    (hb : Localized (rest P) d (q*s) (lowPrice s) (4*(h*cubicScale s))) :
    Localized (rest P) d' (q*descend s) (highPrice (descend s)) (h*cubicScale (descend s)) := by
  have ha := amp_pos hs
  have hv : highPrice (descend s) = (1/2^21)*lowPrice s := by
    rw [highPrice,descend_amp hs,lowPrice]
    ring
  rw [hv]
  have hr := reprice hd (mul_pos hq hs) (mul_pos hq (descend_pos hs)).le
    (mul_le_mul_of_nonneg_left (descend_le hs) hq.le)
    (by unfold lowPrice; positivity) (by norm_num : (0:ℝ) ≤ 1/2^21)
    (by norm_num) (fun _ _ hk => rest_long ho hk) hb
  exact fun i => (hr i).trans (by
    rw [cubic_descend hs]
    linarith only [mul_nonneg hh (show 0 ≤ cubicScale s by unfold cubicScale; positivity)])

variable [Fintype I]

theorem grade_push (e : ℕ → Prop) (U : I → I → ℝ) (P : I → Poly I M) :
    grade e (push U P) = push U (grade e P) := by
  funext i
  simp only [grade,push,Finsupp.filter_sum,Finsupp.filter_smul]

theorem Localized.advance (hv : Localized (rest P) d q p a) (hd : Travel d)
    (hq : 0 < q) (hp : 0 < p) (ha : 0 ≤ a) (hu : Rows (fun i j => U j i) d b) :
    Localized (rest (push U P)) d q p (b*a) := by
  rw [rest,grade_push]
  exact hv.act hp hq hd ha hu

end Reduction

end Kondo
