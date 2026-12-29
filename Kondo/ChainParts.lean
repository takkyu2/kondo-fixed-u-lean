module

public import Kondo.ChainGrade

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

variable {I M L D : Type} {d : I → I → ℝ} {f g : I → ℝ}
  {a b c h p q r s t u v : ℝ} {m : List M} {i j : I}
  {C U H : I → I → ℝ} {J V P Q R N : I → Poly I M} {G : Input I M}
  {dt : ℝ} {X Y : Poly I M} {k : Key I M}
variable {W Z : I → Wire I M} {w : Wire I M}

def pointLink : Link I M ↪ Key I M where
  toFun := fun k => (k.1,[k.2])
  inj' := by rintro ⟨a,x⟩ ⟨b,y⟩; simp

def wires (X : Poly I M) : Wire I M :=
  Finsupp.comapDomain pointLink X pointLink.injective.injOn

theorem wires_at (X : Poly I M) (m : List M) (i : I) :
    wires X (m,i) = X (m,[i]) := rfl

theorem embed_wire_eq (w : Wire I M) : embedWire w = Finsupp.embDomain pointLink w := by
  apply evalF_ext
  intro l
  rw [embed_eval,evalF,evalF,Finsupp.sum_embDomain]
  rfl

theorem wire_recover (X : Poly I M) :
    embedWire (wires X) = X.filter (fun k => k.2.length = 1) := by
  rw [embed_wire_eq]
  let Y := X.filter (fun k => k.2.length = 1)
  have h : wires X = wires Y := by
    ext k
    rcases k with ⟨m,i⟩
    simp [wires_at,Y]
  rw [h,wires]
  apply Finsupp.embDomain_comapDomain
  rintro ⟨m,A⟩ hh
  change (m,A) ∈ Y.support at hh
  rw [show Y = X.filter (fun k => k.2.length = 1) by rfl,Finsupp.support_filter] at hh
  have hv : A.length = 1 := (mem_filter.mp hh).2
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hv
  exact ⟨(m,i),rfl⟩

def rest (P : I → Poly I M) := grade (fun n => n ≠ 1) P

theorem rest_at (P : I → Poly I M) (i : I) :
    rest P i = (P i).filter (fun k => k.2.length ≠ 1) := by
  ext k
  simp only [rest,grade,Finsupp.filter_apply]
  split <;> simp_all

theorem unpack_wire (P : I → Poly I M) (i : I) :
    P i = rest P i + embedWire (wires (P i)) := by
  rw [wire_recover,rest_at,add_comm]
  exact (Finsupp.filter_add_filter_not (P i) (fun k => k.2.length = 1)).symm

theorem rest_odd (hp : ∀ i, InSector 1 (P i)) (i : I) : InSector 1 (rest P i) := by
  intro k hk
  rw [rest_at,Finsupp.support_filter] at hk
  exact hp i k (mem_filter.mp hk).1

theorem rest_long (hp : ∀ i, InSector 1 (P i)) (hk : k ∈ (rest P i).support) :
    3 ≤ k.2.length := by
  rw [rest_at,Finsupp.support_filter] at hk
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
  have h : k.2.length%2 = 1 := hp i _ h₁
  omega

end Reduction

end Kondo
