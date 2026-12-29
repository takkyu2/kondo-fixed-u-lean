module

public import Kondo.ChainAct

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M L D : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b c h p q r s t u v : ℝ} {m : List M} {i j : I}
  {C U H : I → I → ℝ} {J V P Q R N : I → Poly I M} {G : Input I M}
  {dt : ℝ} {X Y : Poly I M} {k : Key I M}
variable {W Z : I → Wire I M} {w : Wire I M}

def wireCost (q : ℝ) (f : I → ℝ) (k : Link I M) := q^k.1.length * (1+f k.2)

def Lines (W : I → Wire I M) (d : I → I → ℝ) (q a : ℝ) :=
  ∀ i, budgetF (W i) (wireCost q (d i)) ≤ a

theorem Lines.splice (hw : Lines W d q a) (hd : Travel d)
    (hq : 0 < q) (hp : 0 < p) (hb : 0 ≤ b) (hP : Localized P d q p b) :
    Localized (fun i => Reduction.splice (W i) P) d q p (a*b) := by
  intro i
  refine (splice_bound _ _ (fun k => (legCost_pos hq hp _ k).le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw i) hb)
  rw [mul_comm _ b,← budgetF_mul]
  apply budgetF_mono
  intro k _
  have he (u : Key I M) :
      legCost q p (d i) (extendMark k.1 u) = q^k.1.length*legCost q p (d i) u := by
    simp only [extendMark,legCost,unitCost,List.length_append,pow_add]
    ring
  simp only [he,budgetF_mul]
  refine (mul_le_mul_of_nonneg_left ((hd.move hp hq _ i k.2).trans
    (mul_le_mul_of_nonneg_left (hP k.2) (add_nonneg zero_le_one (hd.nn i k.2))))
    (pow_nonneg hq.le _)).trans_eq ?_
  unfold wireCost
  ring

variable [Fintype I]

theorem Lines.wind (hw : Lines W d q a) (hd : Travel d)
    (hq : 0 < q) (hp : 0 < p) (hb : 0 ≤ b) (hP : Localized P d q p b)
    (hs : 0 ≤ s) (hh : Rows H d s) :
    Localized (Reduction.wind W H P) d q p (a*(s*b)) :=
  hw.splice hd hq hp (mul_nonneg hs hb) (hP.act hp hq hd hb hh)

theorem Localized.peak (P : I → Poly I M) (hq : 0 < q) (hp : 0 < p)
    (h : ∀ b, 0 ≤ b → Localized P d q p b →
      ∀ i, budgetF (P i) (legCost q p (d i)) ≤ (a+b)/2) : Localized P d q p a := by
  intro i
  let v (j : I) := budgetF (P j) (legCost q p (d j))
  obtain ⟨j,_,hj⟩ := exists_max_image univ v ⟨i,mem_univ _⟩
  have ht : 0 ≤ v j := budgetF_nn _ fun k => (legCost_pos hq hp _ k).le
  have hx : v j ≤ (a+v j)/2 := h _ ht (fun x => hj _ (mem_univ x)) j
  exact (hj i (mem_univ i)).trans (by linarith only [hx])

end Reduction

end Kondo
