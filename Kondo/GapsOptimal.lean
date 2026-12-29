module

public import Kondo.GapsCount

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

def Optimal (S : Set (Op V)) (n : ℕ) (E : Op V) (L : List (Op V)) :=
  L ∈ book S n ∧ ∀ P ∈ book S n, score E P ≤ score E L ∧
    (score E P = score E L → active L ≤ active P)

theorem exists_optimal (hs : S.Finite) (hl : L ∈ book S n) (E : Op V) :
    ∃ P, Optimal S n E P := by
  have hb := finite_book hs n
  have hn : hb.toFinset.Nonempty := ⟨_,hb.mem_toFinset.mpr hl⟩
  obtain ⟨B,hB,hm⟩ := Finset.exists_max_image _ (score E) hn
  let F := hb.toFinset.filter fun x => score E x = score E B
  have hf : F.Nonempty := ⟨B,mem_filter.mpr ⟨hB,rfl⟩⟩
  obtain ⟨P,hP,hmin⟩ := Finset.exists_min_image _ active hf
  obtain ⟨hp,he⟩ := mem_filter.mp hP
  refine ⟨P,hb.mem_toFinset.mp hp,fun Q hQ => ⟨?_,fun h => ?_⟩⟩
  · exact (hm Q (hb.mem_toFinset.mpr hQ)).trans_eq he.symm
  exact hmin Q (mem_filter.mpr ⟨hb.mem_toFinset.mpr hQ,h.trans he⟩)

theorem Optimal.rotate (h : Optimal S n E (P++Q)) : Optimal S n E (Q++P) := by
  have hn := h.1.1
  rw [List.length_append,add_comm,← List.length_append] at hn
  refine ⟨⟨hn,fun A ha => h.1.2 A (by simpa [or_comm] using ha)⟩,?_⟩
  rw [score_rotate,active_append,add_comm,← active_append]
  exact h.2

omit [Fintype V] in
theorem split_even (h : (A::L).length = k+1+(k+1)) :
    ∃ P B Q, L = P++B::Q ∧ P.length = k ∧ Q.length = k := by
  rw [List.length_cons] at h
  have hl : (L.take k).length = k := by rw [List.length_take,min_eq_left (by omega)]
  have hs : (L.drop k).length = k+1 := by rw [List.length_drop];omega
  have he := List.take_append_drop k L
  cases hq : L.drop k with
  | nil => simp [hq] at hs
  | cons B Q =>
    rw [hq,List.length_cons] at hs
    rw [hq] at he
    exact ⟨_,B,Q,he.symm,hl,Nat.succ.inj hs⟩

end Gaps

end Reduction

end Kondo
