module

public import Kondo.ChainBox
public import Kondo.ChainCost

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
variable [Fintype I] [Fintype M]

def Driven (W : I → Wire I M) (H : I → I → ℝ) (P Q : I → Poly I M) :=
  ∀ i, Q i = clip (P i + wind W H Q i)

theorem Lines.nonsingular (hw : Lines W d q a) (hd : Travel d)
    (hq : 0 < q) (hs : 0 ≤ s) (hh : Rows H d s) (hc : a*s ≤ 1/2)
    (Q : I → Poly I M) (he : Q = fun i => clip (Reduction.wind W H Q i)) : Q = 0 := by
  have hQ : Localized Q d q 1 0 := by
    refine Localized.peak Q hq zero_lt_one ?_
    intro b hb hv i
    have hlt := hw.wind hd hq zero_lt_one hb hv hs hh i
    have hc' := (clip_cost _ (fun k => (legCost_pos hq zero_lt_one _ k).le)).trans hlt
    exact (congrArg (fun P => budgetF P (legCost q 1 (d i))) (congrFun he i)).trans_le
      (hc'.trans (by linarith only [mul_le_mul_of_nonneg_right hc hb]))
  funext i
  exact budgetF_of_zero (fun k => legCost_pos hq zero_lt_one _ k) (hQ i)

theorem Lines.solve (hw : Lines W d q a) (hd : Travel d)
    (hq : 0 < q) (hs : 0 ≤ s) (hh : Rows H d s) (hc : a*s ≤ 1/2)
    (P : I → Poly I M) : ∃ Q, Driven W H P Q := by
  obtain ⟨Q,hQ⟩ := finite_implicit (Reduction.wind W H) (hw.nonsingular hd hq hs hh hc) P
  exact ⟨Q,fun i => congrFun hQ i⟩

theorem Driven.unique (h : Driven W H P Q) (h' : Driven W H P R)
    (hw : Lines W d q a) (hd : Travel d) (hq : 0 < q) (hs : 0 ≤ s)
    (hh : Rows H d s) (hc : a*s ≤ 1/2) : Q = R := by
  apply sub_eq_zero.mp
  apply hw.nonsingular hd hq hs hh hc
  funext i
  rw [Pi.sub_apply,h i,h' i,map_sub,Pi.sub_apply]
  ext k
  simp only [clip,Finsupp.sub_apply,Finsupp.filter_apply,Finsupp.add_apply]
  split <;> ring

theorem Driven.bound (h : Driven W H P Q) (hw : Lines W d q a) (hd : Travel d)
    (hq : 0 < q) (hp : 0 < p) (hs : 0 ≤ s) (hh : Rows H d s)
    (hc : a*s ≤ 1/2) (hP : Localized P d q p r) : Localized Q d q p (2*r) := by
  apply Localized.peak Q hq hp
  intro b hb hv i
  rw [h i]
  have he (k : Key I M) := (legCost_pos hq hp (d i) k).le
  refine (clip_cost _ he).trans ((budgetF_add _ _ he).trans ?_)
  exact (add_le_add (hP i) (hw.wind hd hq hp hb hv hs hh i)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hc hb])

end Reduction

end Kondo
