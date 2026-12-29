module

public import Kondo.OmitRemove

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

def rowError (V : Type) [Fintype V] (T p : ℝ) :=
  inflation V T p * Fintype.card V * stepPrice p

theorem rowError_nn (V : Type) [Fintype V] (T p : ℝ) : 0 ≤ rowError V T p :=
  mul_nonneg (mul_nonneg (inflation_pos V T p).le (by positivity)) (step_price_nn _)

theorem omit_cost (ht : 0 < T) (hn : 0 < n) (r : MildRow (rowStep T n) g u p)
    (hc : ∀ i j, C j i = -C i j) (hf : Paid a f)
    (h : ∀ w, |pf C w| ≤ p^w.length) (M : Set (Fin n)) :
    |expand id (ticks V n) (rowStep T n) g u 0 C f W -
      expand id (stream V M) (rowStep T n) g u 0 C f W| ≤
        a * rowError V T p * p^W.length * M.toFinset.card * rowStep T n := by
  have hp := r.nnfee
  have hd := step_pos ht hn
  have he : Uniform id W p (p^W.length) (Gas.vacuum C) := by
    apply paid_vacuum (pow_nonneg hp _)
    intro Z
    rw [List.map_id,mul_comm,← pow_add,← List.length_append]
    exact h _
  have hb := (he.delete r hc (fun x => decide (x.1 ∉ M)) (ticks V n)).2 hf []
  rw [ticks_lost V M,LinearMap.sub_apply,Pi.sub_apply,← stream_filter] at hb
  simp only [List.map_nil,List.nil_append,List.length_nil,pow_zero,mul_one,Nat.cast_mul] at hb
  refine hb.trans ?_
  have ha := hf.pos
  have hw := step_price_nn p
  unfold rowError
  linarith only [mul_le_mul_of_nonneg_right (inflate V p ht hn)
    (show 0 ≤ a*p^W.length*M.toFinset.card*Fintype.card V*rowStep T n*stepPrice p by positivity)]

end Chrono

end Reduction

end Kondo
