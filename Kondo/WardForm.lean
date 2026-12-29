module

public import Kondo.WardPhase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M D : Type} {C U d : I → I → ℝ} {V J P Q R : I → Poly I M}
  {G : Input I M} {X Y : Poly I M} {q p dt a b : ℝ} {i j : I} {m : List M}
  {A B L : List I} {k u : Key I M}
variable {e f : Warp I M}

namespace Warp

def twist (e : Warp I M) (l : Key I M → ℝ) (k : Key I M) := e.phase k * l (e.key k)

def turn (e : Warp I M) (X : Poly I M) :=
  bindF X fun k => Finsupp.single (e.key k) (e.phase k)

def act (e : Warp I M) (P : I → Poly I M) (i : I) :=
  e.root (e.fields.symm i) • e.turn (P (e.fields.symm i))

theorem turn_eval (e : Warp I M) (X : Poly I M) (l : Key I M → ℝ) :
    evalF (e.turn X) l = evalF X (e.twist l) := by
  simp only [turn,evalF_bind,evalF_single]
  rfl

theorem turn_at (e : Warp I M) (X : Poly I M) (k : Key I M) :
    e.turn X (e.key k) = e.phase k * X k := by
  rw [← evalF_pick,turn_eval,← evalF_pick X,← evalF_factor]
  apply evalF_same
  intro x _
  by_cases h : x = k <;> simp [twist,h]

theorem act_apply (e : Warp I M) (P : I → Poly I M) (i : I) :
    e.act P (e.fields i) = e.root i • e.turn (P i) := by simp [act]

theorem act_at (e : Warp I M) (P : I → Poly I M) (i : I) (k : Key I M) :
    e.act P (e.fields i) (e.key k) = e.root i * (e.phase k * P i k) := by
  rw [act_apply,Finsupp.smul_apply,smul_eq_mul,turn_at]

theorem act_eval (e : Warp I M) (P : I → Poly I M) (i : I) (l : Key I M → ℝ) :
    evalF (e.act P (e.fields i)) l = e.root i * evalF (P i) (e.twist l) := by
  rw [act_apply,evalF_scale,turn_eval]

theorem act_next (e f : Warp I M) (P : I → Poly I M) :
    (e.next f).act P = f.act (e.act P) := by
  funext i
  ext k
  obtain ⟨i,rfl⟩ := (e.next f).fields.surjective i
  obtain ⟨k,rfl⟩ := (e.next f).key.surjective k
  rw [act_at,key_next,show (e.next f).fields i = f.fields (e.fields i) by rfl,
    act_at,act_at,phase_next,root_next]
  ring

end Warp

end Reduction

end Kondo
