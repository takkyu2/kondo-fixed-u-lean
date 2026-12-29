module

public import Kondo.PauliAverage

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas

variable {X I M : Type} {a : Dir} {d e : Bool} {x : X} {g u dt s q δ r : ℝ}
  {C U H : I → I → ℝ} {V P Q : I → Poly I M} {A B L : Poly I M} {k : Key I M}
  {F : Warp I M} {l : List (Token X)}

def projectedPair (a : Dir) (A : VertexPoly X) := symPair true a (symPair false a A)

theorem projected_charge (a : Dir) (A : VertexPoly X)
    (h : projectedPair a A (l,[]) ≠ 0) : chargeSum l = axis a := by
  rw [projectedPair,sym_scalar,sym_scalar] at h
  apply pauli_sep
  intro d
  by_contra hn
  have he : 1 + pauliChar d (axis a) * pauliChar d (chargeSum l) = 0 := by
    unfold pauliChar signBit at hn ⊢
    split_ifs at * <;> norm_num at *
  cases d <;> simp [he] at h

theorem projected_cost (a : Dir) (A : VertexPoly X) {w : Key (Gas.Field X) (Token X) → ℝ}
    (hw : ∀ i, 0 ≤ w i) (he : ∀ d k, w ((pauliWarp X d).key k) = w k) :
    budgetF (projectedPair a A) w ≤ budgetF A w :=
  (sym_cost true _ _ hw (he _)).trans (sym_cost false _ _ hw (he _))

variable {F₀ R K : I → I → ℝ} {W W' : Weight I M} [Fintype I]

theorem Observes.half (ha : Observes W W' F₀ R K A) (hb : Observes W W' F₀ R K B) :
    Observes W W' F₀ R K ((1/2:ℝ) • (A+B)) := by
  intro L D T ht l Y
  rw [evalF_scale,evalF_add,← ha ht,← hb ht]
  ring

omit [Fintype I] in
theorem turn_add (F : Warp I M) (A B : Poly I M) (c : ℝ) :
    F.turn (c • (A+B)) = c • (F.turn A + F.turn B) := by
  apply evalF_ext
  intro l
  rw [Warp.turn_eval,evalF_scale,evalF_scale,evalF_add,evalF_add,Warp.turn_eval,Warp.turn_eval]

end Reduction

end Kondo
