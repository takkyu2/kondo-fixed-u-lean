module

public import Kondo.LadderFlowState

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

structure Solved (dt : ℝ) (C U d : I → I → ℝ) (q δ s : ℝ) (V P Q : I → Poly I M) :
    Prop where
  level : Level V d q δ s
  gate : Gate dt C U d s
  source : Localized P d (q*s) (lowPrice s) (sourceSize δ s)
  full : Transmit dt C U V P Q

theorem Solved.stock (k : Solved dt C U d q δ s V P Q) :
    Localized Q d (q*s) (lowPrice s) (2^3*δ*s*lowPrice s) := by
  have h := k.level
  have hs := h.scale
  have hd := h.pos
  have ha := amp_pos hs
  have hp : 0 < lowPrice s := by unfold lowPrice; positivity
  have hq := mul_pos h.account hs
  have hn := k.gate.row
  have hc : (3/2)*δ*s*(2^26/s) ≤ 1/2 := by
    rw [show (3/2)*δ*s*(2^26/s) = (3/2)*2^26*δ by field_simp]
    linarith only [h.small]
  have ht := h.one.wind h.hd hq hp hp.le (Lines.letter h.hd (q*s) _) (by norm_num) hn
  have hy : Localized (P + wind (cables V) U letter) d (q*s) (lowPrice s)
      (2^2*δ*s*lowPrice s) := by
    intro i
    refine (budgetF_add _ _ (fun k => (legCost_pos hq hp (d i) k).le)).trans ?_
    refine (add_le_add ((k.source i).trans (size_le hd hs h.unit)) (ht i)).trans ?_
    unfold lowPrice
    linarith only [mul_pos (mul_pos hd hs) ha]
  refine (Driven.bound k.full.response h.one h.hd hq hp (by positivity)
    k.gate.high hc hy).raise ?_
  exact le_of_eq (by ring)

theorem Solved.lines (k : Solved dt C U d q δ s V P Q) :
    Lines (cables Q) d (q*s) (2^3*δ*s) := by
  have h := k.level
  have ha := amp_pos h.scale
  have hp : 0 < lowPrice s := by unfold lowPrice; positivity
  exact (k.stock.cables h.hd (mul_pos h.account h.scale) hp).raise
    (le_of_eq (mul_div_cancel_right₀ _ hp.ne'))

theorem Solved.loose (k : Solved dt C U d q δ s V P Q) :
    Lines (cables (push U Q)) d (q*s) (2^4*δ*s) := by
  have h := k.level
  have hs := h.scale
  have hd := h.pos
  have ha := amp_pos hs
  have hp : 0 < lowPrice s := by unfold lowPrice; positivity
  have hq := mul_pos h.account hs
  have hb := k.stock.act hp hq h.hd (by positivity) k.gate.rows
  exact (hb.cables h.hd hq hp).raise (by field_simp; exact le_rfl)

theorem Solved.bare (k : Solved dt C U d q δ s V P Q) :
    Mass (cables Q) (ticket (q*s)) (2^3*δ*s) :=
  k.lines.mass k.level.hd (mul_pos k.level.account k.level.scale)

end Reduction

end Kondo
