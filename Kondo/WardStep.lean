module

public import Kondo.WardCut
public import Kondo.WardLayer
public import Kondo.WardNorm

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
variable [Fintype I] [Fintype M]

namespace Warp

theorem Fits.step (he : e.Fits C U d V) (ho : ∀ i, InSector 1 (V i))
    (h : Step C U (joined dt C V) G) :
    Step C U (joined dt C V) (e.pull G) := by
  refine ⟨e.pull_skew h.skew,?_,?_⟩
  · intro u A hn
    have hh := h.finite (e.key u) (A.map e.fields) (right_ne_zero_of_mul hn)
    simpa [key_apply] using hh
  intro u i
  funext A
  rw [he.rem,h.root,Pi.add_apply,Pi.add_apply,he.tail,he.layer ho,mul_add]

omit [Fintype I] [Fintype M] in
theorem act_rest (e : Warp I M) (V : I → Poly I M) :
    e.act (rest V) = rest (e.act V) := by
  funext i
  ext k
  obtain ⟨i,rfl⟩ := e.fields.surjective i
  obtain ⟨k,rfl⟩ := e.key.surjective k
  rw [act_at,rest_at,rest_at,Finsupp.filter_apply,Finsupp.filter_apply,act_at]
  simp only [key_apply,List.length_map]
  split <;> simp

theorem Fits.exact (he : e.Fits C U d V) (ho : ∀ i, InSector 1 (V i))
    (hp : ∀ i, Exact C U (joined dt C V) (rest V i) (P i)) (i : I) :
    Exact C U (joined dt C V) (rest V i) (e.act P i) := by
  obtain ⟨j,rfl⟩ := e.fields.surjective i
  intro G h
  have hh := hp j _ (he.step ho h)
  rw [pull_sample,pull_boundary] at hh
  have hx : e.act (rest V) = rest V := by rw [act_rest,he.fixed]
  rw [act_eval,hh,fixed_eval hx]

end Warp

end Reduction

end Kondo
