module

public import Kondo.PortUpdate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Noise

variable {I M L : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b h k p q r s t u v w z : ℝ} {A B W : List I} {m : List M} {i x y : I}
variable {C U : I → I → ℝ} {J : I → Poly I M} {G : Input I M}
  {v₀ : Poly I M} {L₀ : Key I M}
variable {V R : I → Poly I M} {dt : ℝ}

structure Travel (d : I → I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ d i j
  diag : ∀ i, d i i = 0
  sym : ∀ i j, d i j = d j i
  tri : ∀ i j k, d i k ≤ d i j + d j k

theorem Travel.scale (hd : Travel d) (ha : 0 ≤ a) :
    Travel (fun i j => a*d i j) := by
  refine ⟨fun i j => mul_nonneg ha (hd.nn i j),fun i => by rw [hd.diag,mul_zero],
    fun i j => congrArg (a*·) (hd.sym _ _),?_⟩
  intro i j k
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hd.tri _ _ _) ha

theorem Travel.move (hd : Travel d) (hp : 0 < p) (hq : 0 < q) (P : Poly I M) (i j : I) :
    budgetF P (legCost q p (d i)) ≤ (1+d i j)*budgetF P (legCost q p (d j)) := by
  rw [← budgetF_mul]
  apply budgetF_mono
  intro k _
  rw [legCost,legCost,mul_left_comm (1+_)]
  apply mul_le_mul_of_nonneg_left _ (unitCost_pos hq hp k).le
  have hr := reach_move (hd.tri i j) (hd.nn i j) k.2
  linarith only [hr,mul_nonneg (hd.nn i j) (reach_nn (d j) k.2)]

variable [Fintype I]

def Localized (V : I → Poly I M) (d : I → I → ℝ) (q p a : ℝ) : Prop :=
  ∀ i, budgetF (V i) (legCost q p (d i)) ≤ a

def Rows (U d : I → I → ℝ) (s : ℝ) :=
  ∀ i, ∑ j, |U i j| * (1+d i j) ≤ s

theorem Localized.act (hv : Localized V d q p a) (hp : 0 < p) (hq : 0 < q)
    (hd : Travel d) (ha : 0 ≤ a) (hu : Rows U d s) :
    Localized (fun i => ∑ j, U i j • V j) d q p (s*a) := by
  intro i
  refine (budgetF_sum _ _ (fun k => (legCost_pos hq hp _ k).le)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (hu i) ha)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [budgetF_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hd.move hp hq _ i j).trans (mul_le_mul_of_nonneg_left
    (hv j) (add_nonneg zero_le_one (hd.nn i j)))) (abs_nonneg _)

theorem Rows.linear (hu : Rows U d s) (hp : 0 < p) (hr : s*p ≤ r/4) (i : I) :
    ∑ j, |U i j| * (p*(1+d i j)) ≤ r/4 := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hu i) hp.le).trans hr)
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun j _ => by ring)

theorem permit_of_rows (hc : ∀ i j, C j i = -C i j)
    (hg : Gaussian C b) (hb : 0 ≤ b) (hr : 0 < r) (hp : 0 < p) (hq : 0 < q)
    (hd : Travel d) (hu : Rows U d s) (hw : s*p ≤ r/4)
    (hj : Rows (fun i j => dt*C i j) d t)
    (hv : Localized V d q (b+r) a) (ha : 0 ≤ a) (hk : t*a ≤ r/4) :
    Permit C U (joined dt C V) d b r p q :=
  ⟨hc,hg,hb,hr,hp,hq,hd.nn,hu.linear hp hw,
    fun i => (hv.act (add_pos_of_nonneg_of_pos hb hr) hq hd ha hj i).trans hk⟩

variable [Fintype M]

theorem Permit.map (h : Permit C U (joined dt C V) d b r p q)
    (hd : Travel d) (ho : ∀ i, InSector 1 (V i))
    (hR : ∀ i, InSector 1 (R i)) :
    ∃ Q : I → Poly I M, (∀ i, InSector 1 (Q i)) ∧
      (∀ i, Exact C U (joined dt C V) (R i) (Q i)) ∧
      ∀ i, budgetF (Q i) (legCost q p (d i)) ≤ budgetF (R i) (legCost q (b+r) (d i)) := by
  have he (i : I) := h.reduce (hd.tri i) (InSector.joined ho dt C) (hR i)
  choose Q hq heq hcost using he
  exact ⟨Q,hq,heq,hcost⟩

end Reduction

end Kondo
