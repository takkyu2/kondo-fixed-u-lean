module

public import Kondo.ChainCost
public import Kondo.ChainShift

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

theorem Step.trail_long (h : Step C U J G) (hm : Fintype.card M < m.length) :
    Reduction.trail G m = 0 := by
  funext k A
  apply h.long
  simp only [restricted,Set.mem_ofPred_eq,extendMark,List.length_append]
  omega

theorem Lines.fade (hw : Lines W d q a) (hd : Travel d)
    (hq : 0 < q) (hs : 0 ≤ s) (hh : Rows H d s) (hc : a*s ≤ 1/2)
    (Y : I → List M → ℝ)
    (hy : ∀ i (m : List M), Fintype.card M < m.length → Y i m = 0)
    (he : ∀ i m, Y i m =
      evalF (W i) (fun k => ∑ j, H k.2 j * Y j (k.1++m))) : ∀ i m, Y i m = 0 := by
  intro i m
  let D := {m : List M | m.length ≤ Fintype.card M}
  let _ : Fintype D := (List.finite_length_le M _).fintype
  let v (x : I × D) := |Y x.1 x.2.val| / q^x.2.val.length
  obtain ⟨x,_,hx⟩ := exists_max_image univ v ⟨(i,⟨[],Nat.zero_le _⟩),mem_univ _⟩
  have hv : 0 ≤ v x := by unfold v;positivity
  have hu (j : I) (m : List M) : |Y j m| ≤ v x * q^m.length := by
    by_cases ht : m.length ≤ Fintype.card M
    · exact (div_le_iff₀ (by positivity : 0 < q^m.length)).mp
        (hx (j,⟨m,ht⟩) (mem_univ _))
    rw [hy _ _ (not_le.mp ht),abs_zero]
    positivity
  have h (i : I) (m : List M) : |Y i m| ≤ a*(s*v x*q^m.length) := by
    rw [he i m,mul_comm a]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw i) (by positivity))
    rw [← budgetF_mul]
    apply evalF_abs
    intro k _
    have hn : 0 ≤ v x * q^(k.1++m).length := by positivity
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hh k.2) hn).trans ?_)
    · rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hu j _).trans (le_mul_of_one_le_left hn
        (le_add_of_nonneg_right (hd.nn _ _)))) (abs_nonneg _)
    rw [wireCost,List.length_append,pow_add]
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs hv)
      (pow_nonneg hq.le m.length)) (pow_nonneg hq.le k.1.length)) (hd.nn i k.2)
    linarith only [h1]
  have hz : v x ≤ a*s*v x := by
    apply (div_le_iff₀ (by positivity : 0 < q^x.2.val.length)).mpr
    exact (h _ _).trans_eq (by ring)
  have hx0 : v x = 0 := by linarith only [hv,hz,mul_le_mul_of_nonneg_right hc hv]
  have ht := hu i m
  rw [hx0,zero_mul] at ht
  exact abs_nonpos_iff.mp ht

end Reduction

end Kondo
