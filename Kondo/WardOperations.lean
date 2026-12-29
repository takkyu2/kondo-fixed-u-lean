module

public import Kondo.WardMatch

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

theorem act_add (e : Warp I M) (P Q : I → Poly I M) :
    e.act (P+Q) = e.act P + e.act Q := by
  funext i
  ext k
  obtain ⟨i,rfl⟩ := e.fields.surjective i
  obtain ⟨k,rfl⟩ := e.key.surjective k
  simp only [Pi.add_apply,Finsupp.add_apply,act_at,mul_add]

theorem act_smul (e : Warp I M) (a : ℝ) (P : I → Poly I M) :
    e.act (a • P) = a • e.act P := by
  funext i
  ext k
  obtain ⟨i,rfl⟩ := e.fields.surjective i
  obtain ⟨k,rfl⟩ := e.key.surjective k
  simp only [Pi.smul_apply,Finsupp.smul_apply,smul_eq_mul,act_at]
  ring

def actL (e : Warp I M) : (I → Poly I M) →ₗ[ℝ] (I → Poly I M) where
  toFun := e.act
  map_add' := e.act_add
  map_smul' := e.act_smul

theorem act_sum (e : Warp I M) (S : Finset D) (P : D → I → Poly I M) :
    e.act (∑ i ∈ S, P i) = ∑ i ∈ S, e.act (P i) := map_sum e.actL _ _

variable [Fintype I] [Fintype M]

theorem act_clip (e : Warp I M) (P : I → Poly I M) :
    e.act (fun i => clip (P i)) = fun i => clip (e.act P i) := by
  funext i
  ext k
  obtain ⟨i,rfl⟩ := e.fields.surjective i
  obtain ⟨k,rfl⟩ := e.key.surjective k
  rw [act_at,clip,Finsupp.filter_apply,clip,Finsupp.filter_apply,act_at]
  have he : e.key k ∈ restricted I M ↔ k ∈ restricted I M := by
    simp [restricted,key_apply]
  by_cases h : k ∈ restricted I M <;> simp [he,h]

end Warp

end Reduction

end Kondo
