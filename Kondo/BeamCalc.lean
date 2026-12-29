module

public import Kondo.BeamUpdate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

variable {G : (Fin n → V → ℝ) → ℝ}

theorem bill_sum {t : Finset (Fin n)} (ht : t ⊆ s)
    (h : ∀ k ∈ s, ∀ p, G p = ∑ i, p k i * G (Function.update p k (atom i)))
    (h₀ : ∀ p, (∀ k ∈ s, ∃ i, p k = atom i) → |G p| ≤ a)
    (hp : ∀ k ∈ s, k ∉ t → ∃ i, p k = atom i) :
    |G p| ≤ a * ∏ k ∈ t, tax (p k) := by
  induction t using Finset.induction_on generalizing p with
  | empty =>
    rw [prod_empty,mul_one]
    exact h₀ p (fun k hk => hp k hk (notMem_empty _))
  | @insert k t hk ih =>
    have hks := ht (mem_insert_self _ _)
    rw [h k hks p,prod_insert hk,mul_left_comm,tax,Finset.sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hx := ih (p := Function.update p k (atom i)) (fun j hj => ht (mem_insert_of_mem hj)) (by
      intro j hj hn
      by_cases he : j = k
      · exact ⟨i,by simp [he]⟩
      rw [Function.update_of_ne he]
      exact hp j hj (by simp [he,hn]))
    refine hx.trans_eq (congrArg (a * ·) ?_)
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (by rintro rfl; contradiction)]

end Chrono

end Reduction

end Kondo
