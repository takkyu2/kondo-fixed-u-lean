module

public import Kondo.LadderBill
public import Kondo.LadderRange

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

omit [Fintype I] in
theorem ticket_shift (hq : 0 < q) (hl : 0 < l) (hs : l ≤ s) (hm : m ≠ []) :
    ticket (q*l) m / l ≤ ticket (q*s) m / s := by
  have hs' := hl.trans_le hs
  have hh : (l/s)^m.length ≤ l/s := by
    simpa using pow_le_pow_of_le_one (div_pos hl hs').le
      ((div_le_one hs').mpr hs) (List.length_pos_of_ne_nil hm)
  rw [ticket,ticket,show q*l=l/s*(q*s) by field_simp,mul_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ (q*s)^m.length)) hl.le).trans_eq ?_
  field_simp

theorem scaled_bill (h : ChargeMap ψ) (hq : 0 < q) (hl : 0 < l) (hs : l ≤ s)
    (hz : Mass Z (priceAt ψ q l) b) (hb : 0 ≤ b)
    (hh : ‖H‖ ≤ r) (ha : Anchored H Z ψ (q*l) c) (hc : 0 ≤ c)
    (m : List M) (i : I) :
    ∑ j, |H i j| * budgetF (Z j) (fun x => priceAt ψ q l (x.1++m)) ≤
      (r*b)*priceAt ψ q l m + (c/s)*ticket (q*s) m := by
  by_cases hm : m = []
  · subst m
    simp only [List.append_nil,price_nil,mul_one,ticket,List.length_nil,pow_zero]
    have hs' := hl.trans_le hs
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Mesh.row_le H i).trans hh) hb)
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
  refine (anchored_bill h hq hl hz hb hh ha m i).trans (add_le_add
    (mul_comm _ _).le ((mul_le_mul_of_nonneg_right (ticket_shift hq hl hs hm) hc).trans_eq ?_))
  ring

theorem Mass.product (h : ChargeMap ψ) (hq : 0 < q) (hl : 0 < l) (hs : l ≤ s)
    (hW : Mass W (priceAt ψ q l) a) (hz : Mass Z (priceAt ψ q l) b) (hb : 0 ≤ b)
    (hraw : Mass W (ticket (q*s)) t)
    (hh : ‖H‖ ≤ r) (ha : Anchored H Z ψ (q*l) c) (hc : 0 ≤ c) :
    Mass (joinedWire W H Z) (priceAt ψ q l) (r*b*a + c/s*t) := by
  intro i
  have hr := (norm_nonneg _).trans hh
  have hs' := hl.trans_le hs
  refine (joined_cost _ _ _ (h.fee hq hl) i).trans ?_
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hW i) (by positivity))
    (mul_le_mul_of_nonneg_left (hraw i) (by positivity)))
  rw [← budgetF_mul,← budgetF_mul,← budgetF_plus]
  exact budgetF_mono _ fun k _ => scaled_bill h hq hl hs hz hb hh ha hc _ _

end Reduction

end Kondo
