module

public import Kondo.GapsHold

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

open Kondo.Gas
open scoped Matrix.Norms.Elementwise

theorem normalize (h : Cap A r) : Cap (r⁻¹ • A) 1 ∧ r • (r⁻¹ • A) = A := by
  rcases h.1.eq_or_lt with hr|hr
  · subst r
    have hz : A = 0 := norm_le_zero_iff.mp h.sup_norm
    simp only [hz,smul_zero]
    exact ⟨Cap.zero.mono zero_le_one,trivial⟩
  refine ⟨(h.scale _).mono ?_,smul_inv_smul₀ hr.ne' A⟩
  rw [abs_of_pos (by positivity),inv_mul_cancel₀ hr.ne']

variable {I : Type} {l : List I}

theorem extract (E : Op V) (D : I → Op V) (p : I → ℝ) (l : List I) :
    backwards (fun i => (p i • D i) * E) l =
      (l.map p).prod • run E (l.reverse.map D) := by
  induction l with
  | nil => simp [backwards,run]
  | cons i l ih =>
    rw [backwards_cons,ih,List.reverse_cons,List.map_append,run_append,List.map_singleton,
      List.map_cons,List.prod_cons,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
      mul_comm _ (p i)]
    simp [run]

theorem weighted (he : Eᵀ = E) (D : I → Op V) (p : I → ℝ)
    (h : ∀ i ∈ l, Cap (D i) (p i)) (hn : Even l.length) :
    |trace (backwards (fun i => D i * E) l)| ≤ (l.map p).prod * |trace (E^l.length)| := by
  let F (i) := (p i)⁻¹ • D i
  have hh : ∀ A ∈ l.reverse.map F, Cap A 1 := by
    intro A hA
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hA
    exact (normalize (h i (List.mem_reverse.mp hi))).1
  have hx := hold he hh (by simpa using hn)
  rw [List.length_map,List.length_reverse] at hx
  have heq : backwards (fun i => D i * E) l =
      backwards (fun i => (p i • F i) * E) l := by
    apply congrArg List.prod
    exact List.map_congr_left fun i hi => congrArg (· * E) (normalize (h i
      (List.mem_reverse.mp hi))).2.symm
  have hp : 0 ≤ (l.map p).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (h i hi).1
  rw [heq,extract,trace_smul,smul_eq_mul,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left hx hp

end Gaps

end Reduction

end Kondo
