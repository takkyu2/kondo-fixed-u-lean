module

public import Kondo.LadderFlowWeight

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
variable {d' : I → I → ℝ}

theorem Solved.pass (k : Solved dt C U d q δ s V P Q)
    (hd : Travel d') (he : d' = fun i j => (1/2^32)*d i j)
    (hm : Mass (cables (push U Q)) (ticket (q*descend s)) ((5/4)*δ*descend s)) :
    Level (push U Q) d' q δ (descend s) := by
  have h := k.level
  have hs := h.scale
  have ht := descend_pos hs
  have hv := h.account
  have hδ := h.pos
  refine ⟨hd,hδ,h.small,ht,(descend_le hs).trans h.unit,hv,
    fun i => .sum _ _ (fun j _ => (k.full.odd j).smul _),?_,?_⟩
  · have hh (i j : I) : d' i j ≤ d i j := by
      rw [he]
      exact mul_le_of_le_one_left (h.hd.nn i j) (by norm_num)
    exact k.full.shrink k.gate hh hv (by positivity : 0 ≤ δ/2^78) h.cost k.source
  rw [he]
  have hu := k.loose.lower h.hd (mul_pos hv ht).le
    (mul_le_mul_of_nonneg_left (descend_le hs) hv.le)
  exact (hu.tighten (by norm_num : (0:ℝ) ≤ 1/2^32) hm (mul_pos hv ht)).raise (by
    unfold descend
    linarith only [mul_pos hδ hs])

theorem Solved.symm (k : Solved dt C U d q δ s V P Q) : (Matrix.of U)ᵀ = Matrix.of U := by
  ext i j
  exact k.gate.symmetric i j

theorem Solved.matrix (k : Solved dt C U d q δ s V P Q) :
    cables (push U Q) = onLeft (Matrix.of U) (cables Q) := cables_push _ _ k.symm

theorem Level.solve {P : I → Poly I M} (h : Level V d q δ s) (hg : Gate dt C U d s)
    (hx : Localized P d (q*s) (lowPrice s) (sourceSize δ s))
    (ho : ∀ i, InSector 1 (P i))
    (he : ∀ i, Exact C U (joined dt C V) (rest V i) (P i)) :
    ∃ Q, Solved dt C U d q δ s V P Q := by
  obtain ⟨Q,hQ⟩ := hg.transmit (mul_pos h.account h.scale) h.cost ho he
  exact ⟨Q,h,hg,hx,hQ⟩

theorem Level.reduce (h : Level V d q δ s) (hg : Gate dt C U d s) :
    ∃ P, (∀ i, InSector 1 (P i)) ∧
      Localized P d (q*s) (lowPrice s) (sourceSize δ s) ∧
      ∀ i, Exact C U (joined dt C V) (rest V i) (P i) :=
  hg.reduce (mul_pos h.account h.scale) h.cost h.odd h.many

end Reduction

end Kondo
