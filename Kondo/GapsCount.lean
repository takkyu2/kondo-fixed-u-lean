module

public import Kondo.GapsList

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

def book (S : Set (Op V)) (n : ℕ) : Set (List (Op V)) :=
  {L | L.length = n ∧ ∀ A ∈ L, A ∈ S}

omit [Fintype V] in
theorem finite_book (hs : S.Finite) (n : ℕ) : (book S n).Finite := by
  induction n with
  | zero =>
    exact (Set.finite_singleton []).subset (by intro L h; exact List.length_eq_zero_iff.mp h.1)
  | succ n ih =>
    refine (hs.image2 List.cons ih).subset ?_
    rintro (_|⟨A,L⟩) h
    · simp [book] at h
    exact ⟨A,h.2 _ List.mem_cons_self,L,⟨Nat.succ.inj h.1,
      fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩,rfl⟩

def active (L : List (Op V)) := (L.filter fun x => decide (x ≠ 1)).length

@[simp] theorem active_one (L : List (Op V)) : active (1::L) = active L := by
  simp [active]

theorem active_head (ha : A ≠ 1) (L : List (Op V)) : active (A::L) = active L + 1 := by
  simp [active,ha]

@[simp] theorem active_append (P Q : List (Op V)) :
    active (P++Q) = active P + active Q := by simp [active]

@[simp] theorem active_mirror (L : List (Op V)) : active (mirror L) = active L := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    rw [show mirror (A::L) = mirror L ++ [Aᵀ] by simp [mirror],active_append,ih]
    have he : Aᵀ = 1 ↔ A = 1 :=
      ⟨fun h => by simpa using congrArg Matrix.transpose h,fun h => by simp [h]⟩
    by_cases ha : A = 1 <;> simp [active,he,ha]

theorem reflected_mem (hs : (1:Op V) ∈ S) (ht : ∀ A ∈ S, Aᵀ ∈ S)
    (hl : L ∈ book S k) : reflect L ∈ book S (k+1+(k+1)) := by
  refine ⟨by simp [reflect,mirror,hl.1];omega,?_⟩
  intro A ha
  simp only [reflect,mirror,List.mem_cons,List.mem_append,List.mem_map,List.mem_reverse] at ha
  rcases ha with rfl|⟨B,hb,rfl⟩|rfl|ha
  · exact hs
  · exact ht _ (hl.2 _ hb)
  · exact hs
  exact hl.2 _ ha

end Gaps

end Reduction

end Kondo
