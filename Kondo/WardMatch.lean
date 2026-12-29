module

public import Kondo.WardForm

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

structure Fits (e : Warp I M) (C U d : I → I → ℝ) (V : I → Poly I M) : Prop where
  cov : ∀ i j, C (e.fields i) (e.fields j) = e.parity * e.field i * e.field j * C i j
  pass : ∀ i j, U (e.fields i) (e.fields j) = e.field i * e.field j * U i j
  isom : ∀ i j, d (e.fields i) (e.fields j) = d i j
  fixed : e.act V = V

theorem core_act (P : I → Poly I M) : (core I M).act P = P := by
  funext i
  ext k
  have he : (core I M).key k = k := by simp [key_apply,core]
  have hh := (core I M).act_at P i k
  rw [he] at hh
  have hv : (core I M).field = fun _ => 1 := rfl
  have ht : (core I M).tag = fun _ => 1 := rfl
  rw [phase,hv,ht] at hh
  simpa [core,root,field,parity,signs] using hh

theorem Fits.unit (C U d : I → I → ℝ) (V : I → Poly I M) :
    (core I M).Fits C U d V :=
  ⟨by simp [core,parity,field],by simp [core,field],fun _ _ => rfl,core_act _⟩

theorem Fits.next (he : e.Fits C U d V) (hf : f.Fits C U d V) :
    (e.next f).Fits C U d V := by
  constructor
  · intro i j
    simp only [Warp.next,Equiv.trans_apply,hf.cov,he.cov,parity,field,sign_xor]
    ring
  · intro i j
    simp only [Warp.next,Equiv.trans_apply,hf.pass,he.pass,field,sign_xor]
    ring
  · intro i j
    exact (hf.isom _ _).trans (he.isom _ _)
  rw [act_next,he.fixed,hf.fixed]

theorem fixed_eval (h : e.act P = P) (i : I) (l : Key I M → ℝ) :
    evalF (P (e.fields i)) l = e.root i * evalF (P i) (e.twist l) := by
  rw [← act_eval,h]

theorem fixed_at (h : e.act P = P) (i : I) (k : Key I M) :
    P (e.fields i) (e.key k) = e.root i * (e.phase k * P i k) := by
  rw [← act_at,h]

theorem fixed_of (h : ∀ i l, evalF (P (e.fields i)) l =
    e.root i * evalF (P i) (e.twist l)) : e.act P = P := by
  funext i
  obtain ⟨j,rfl⟩ := e.fields.surjective i
  apply evalF_ext
  intro l
  rw [act_eval,h]

end Warp

end Reduction

end Kondo
