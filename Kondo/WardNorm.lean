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

theorem cost (e : Warp I M) (P : I → Poly I M) (i : I) (l : Key I M → ℝ) :
    budgetF (e.act P (e.fields i)) l = budgetF (P i) (fun k => l (e.key k)) := by
  have hs : (e.act P (e.fields i)).support ⊆ (P i).support.map e.key.toEmbedding := by
    intro k hk
    obtain ⟨x,rfl⟩ := e.key.surjective k
    refine mem_map.mpr ⟨x,Finsupp.mem_support_iff.mpr ?_,rfl⟩
    intro he
    exact Finsupp.mem_support_iff.mp hk (by rw [act_at,he,mul_zero,mul_zero])
  rw [budgetF,Finsupp.sum_of_support_subset _ hs _ (by simp),sum_map]
  simp only [Equiv.coe_toEmbedding,act_at,abs_mul,root_abs,phase_abs,one_mul]
  rfl

theorem isometric (he : e.Fits C U d V) (q p : ℝ) (i : I) (k : Key I M) :
    legCost q p (d (e.fields i)) (e.key k) = legCost q p (d i) k := by
  have heq (A : List I) : reach (d (e.fields i)) (A.map e.fields) = reach (d i) A := by
    induction A with
    | nil => rfl
    | cons x A ih => simp [he.isom,ih]
  simp [legCost,unitCost,key_apply,heq]

theorem Fits.localize (he : e.Fits C U d V) (hp : Localized P d q p a) :
    Localized (e.act P) d q p a := by
  intro i
  obtain ⟨i,rfl⟩ := e.fields.surjective i
  rw [cost]
  simpa only [isometric he] using hp i

theorem odd (e : Warp I M) (hp : ∀ i, InSector 1 (P i)) :
    ∀ i, InSector 1 (e.act P i) := by
  intro i k hk
  obtain ⟨i,rfl⟩ := e.fields.surjective i
  obtain ⟨k,rfl⟩ := e.key.surjective k
  have hm : k ∈ (P i).support := by
    refine Finsupp.mem_support_iff.mpr fun h => Finsupp.mem_support_iff.mp hk ?_
    rw [act_at,h,mul_zero,mul_zero]
  simpa [sector,key_apply] using hp i k hm

end Warp

end Reduction

end Kondo
