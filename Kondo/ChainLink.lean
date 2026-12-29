module

public import Kondo.ChainParts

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

def cables (P : I → Poly I M) := fun i => wires (P i)

theorem embed_cost (w : Wire I M) (hd : Travel d) (q p : ℝ) (i : I) :
    budgetF (embedWire w) (legCost q p (d i)) = p * budgetF w (wireCost q (d i)) := by
  rw [embed_wire_eq,budgetF,Finsupp.sum_embDomain,← budgetF_mul,budgetF]
  apply Finsupp.sum_congr
  intro k _
  simp only [pointLink,Function.Embedding.coeFn_mk,legCost,unitCost,wireCost,List.length_cons,
    List.length_nil,Nat.zero_add,pow_one,reach_cons,reach_nil,max_eq_left (hd.nn i k.2)]
  ring

theorem split_cost (hd : Travel d) (P : I → Poly I M) (i : I) (q p : ℝ) :
    p*budgetF (cables P i) (wireCost q (d i)) + budgetF (rest P i) (legCost q p (d i)) =
      budgetF (P i) (legCost q p (d i)) := by
  rw [← embed_cost _ hd,cables,wire_recover,rest_at]
  exact budgetF_split _ _ _

theorem Localized.cables (hv : Localized P d q p a) (hd : Travel d)
    (hq : 0 < q) (hp : 0 < p) : Lines (Reduction.cables P) d q (a/p) := by
  intro i
  rw [le_div_iff₀ hp,mul_comm]
  have he := budgetF_nn (rest P i) fun k => (legCost_pos hq hp (d i) k).le
  exact (le_add_of_nonneg_right he).trans ((split_cost hd P i q p).trans_le (hv i))

variable [Fintype I] [Fintype M]

omit [Fintype I] [Fintype M] in
theorem Localized.part (hv : Localized P d q p a)
    (hq : 0 < q) (hp : 0 < p) (e : ℕ → Prop) : Localized (grade e P) d q p a :=
  fun i => (budgetF_part _ _ fun _ => (legCost_pos hq hp _ _).le).trans (hv i)

theorem Loaded.remainder_bound (h : Loaded W dt C U P Q) (hw : Lines W d q a)
    (hd : Travel d) (hq : 0 < q) (hp : 0 < p) (hs : 0 ≤ s)
    (hh : Rows (weighted dt C) d s) (hc : a*s ≤ 1/2) (hP : Localized P d q p r) :
    Localized (rest Q) d q p (2*r) :=
  (h.grade (fun n => n ≠ 1) (by simp)).bound hw hd hq hp hs hh hc (hP.part hq hp _)

theorem Loaded.apply (h : Loaded (cables V) dt C U P Q) (ho : ∀ i, InSector 1 (P i))
    (he : ∀ i, Exact C U (joined dt C V) (rest V i) (P i))
    (hw : Lines (cables V) d q a) (hd : Travel d) (hq : 0 < q) (hs : 0 ≤ s)
    (hh : Rows (weighted dt C) d s) (hc : a*s ≤ 1/2) :
    (∀ i, InSector 1 (Q i)) ∧ (∀ i, Exact C U (joined dt C V) (V i) (Q i)) :=
  ⟨h.odd ho hw hd hq hs hh hc,h.exact (unpack_wire V) he hw hd hq hs hh hc⟩

theorem load (hw : Lines W d q a) (hd : Travel d) (hq : 0 < q)
    (hs : 0 ≤ s) (hh : Rows (weighted dt C) d s) (hc : a*s ≤ 1/2)
    (U : I → I → ℝ) (P : I → Poly I M) : ∃ Q, Loaded W dt C U P Q :=
  hw.solve hd hq hs hh hc (P + wind W U letter)

end Reduction

end Kondo
