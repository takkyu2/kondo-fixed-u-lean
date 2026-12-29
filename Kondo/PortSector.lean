module

public import Kondo.PortLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I L M D : Type} {C U F : I → I → ℝ} {B : L → L → ℝ}
  {T : I → L} {A : D → L} {Z : I → D} {dt : ℝ} {i : I}
  {G : List M → List L → ℝ} {V J R : I → Poly I M}

variable {n : ℕ} {P Q : Poly I M}

theorem InSector.apply (h : InSector n P) (k : Key I M) (hk : ¬sector n k) : P k = 0 :=
  Classical.byContradiction fun hz => hk (h k (Finsupp.mem_support_iff.mpr hz))

theorem inSector_of (h : ∀ k, ¬sector n k → P k = 0) : InSector n P := by
  intro k hk
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hk) (h k hn)

theorem InSector.sum (S : Finset D) (p : D → Poly I M)
    (h : ∀ i ∈ S, InSector n (p i)) : InSector n (∑ i ∈ S, p i) := by
  apply inSector_of
  intro k hk
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hni ih =>
    rw [sum_insert hni,Finsupp.add_apply,(h i (mem_insert_self i S)).apply k hk,
      ih (fun j hj => h j (mem_insert_of_mem hj)),add_zero]

theorem InSector.smul (h : InSector n P) (a : ℝ) : InSector n (a • P) := by
  apply inSector_of
  intro k hk
  rw [Finsupp.smul_apply,h.apply k hk,smul_zero]

theorem InSector.add (h : InSector n P) (j : InSector n Q) : InSector n (P+Q) := by
  apply inSector_of
  intro k hk
  rw [Finsupp.add_apply,h.apply k hk,j.apply k hk,add_zero]

theorem InSector.joined [Fintype I] (h : ∀ i, InSector n (V i)) (dt : ℝ)
    (C : I → I → ℝ) (i : I) : InSector n (joined dt C V i) :=
  .sum _ _ (fun j _ => (h j).smul _)

theorem sector_one {k : Key I M} (h : sector 1 k) : (-1:ℝ)^k.2.length = -1 := by
  have he : k.2.length % 2 = 1 := h
  rw [show k.2.length = 2*(k.2.length/2)+1 by omega,pow_succ,pow_mul]
  norm_num

end Reduction

end Kondo
