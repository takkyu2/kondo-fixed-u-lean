module

public import Kondo.GapsOptimal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Gaps

variable {V : Type} [Fintype V] {A B D E X Y : Op V} {L P Q : List (Op V)} {n k : ℕ}
  {S : Set (Op V)} {r : ℝ}

structure Family (S : Set (Op V)) : Prop where
  id : 1 ∈ S
  sym : ∀ X ∈ S, Xᵀ ∈ S
  cap : ∀ X ∈ S, Cap X 1

theorem Optimal.head (h : Optimal S (k+1+(k+1)) E (A::L))
    (hs : Family S) (he : Eᵀ = E) : A = 1 := by
  by_contra ha
  obtain ⟨P,B,Q,rfl,hp,hq⟩ := split_even h.1.1
  have hP : P ∈ book S k := ⟨hp,fun X hx => h.1.2 X (by simp [hx])⟩
  have hQ : Q ∈ book S k := ⟨hq,fun X hx => h.1.2 X (by simp [hx])⟩
  have hx := h.2 _ (reflected_mem hs.id hs.sym hP)
  have hy := h.2 _ (reflected_mem hs.id hs.sym hQ)
  have ht := two_scores he (hs.cap A (h.1.2 _ List.mem_cons_self))
    (hs.cap B (h.1.2 _ (by simp))) P Q
  rw [List.cons_append] at ht
  have hu := hx.2 (by linarith only [ht,hx.1,hy.1])
  have hv := hy.2 (by linarith only [ht,hx.1,hy.1])
  simp only [reflect,active_one,active_append,active_mirror,active_head ha] at hu hv
  by_cases hb : B = 1
  · rw [hb,active_one] at hu hv
    omega
  rw [active_head hb] at hu hv
  omega

theorem Optimal.score (h : Optimal S (k+1+(k+1)) E L)
    (hs : Family S) (he : Eᵀ = E) : Gaps.score E L = |trace (E^(k+1+(k+1)))| := by
  have hall (X) (hx : X ∈ L) : X = 1 := by
    obtain ⟨P,Q,rfl⟩ := List.append_of_mem hx
    exact h.rotate.head hs he
  have hl : run E L = E^L.length := by
    clear h
    induction L with
    | nil => simp [run]
    | cons A L ih =>
      rw [run_cons,hall _ List.mem_cons_self,one_mul,gap,ih (fun x hx =>
        hall x (List.mem_cons_of_mem _ hx)),List.length_cons,pow_succ']
  rw [Gaps.score,hl,h.1.1]

end Gaps

end Reduction

end Kondo
