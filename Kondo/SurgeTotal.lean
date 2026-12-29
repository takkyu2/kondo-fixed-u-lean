module

public import Kondo.SurgeDual

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

theorem extent_sum {I : Type} (s : Finset I) (X : I → Op V)
    (h : ∀ φ : I → Probe V, (∀ i, Test (φ i) 1) → ∑ i ∈ s, φ i (X i) ≤ a) :
    ∑ i ∈ s, extent (X i) ≤ a := by
  induction s using Finset.induction_on generalizing a with
  | empty => simpa using h (fun _ => 0) (fun _ => trivial V)
  | @insert i s hi ih =>
    rw [sum_insert hi,← le_sub_iff_add_le]
    apply extent_le
    intro f hf
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro φ hφ
    let ψ (j : I) := if j = i then f else φ j
    have ht : ∀ j, Test (ψ j) 1 := by
      intro j
      unfold ψ
      split
      · exact hf
      exact hφ j
    have hh := h ψ ht
    rw [sum_insert hi] at hh
    have he : ∑ j ∈ s, ψ j (X j) = ∑ j ∈ s, φ j (X j) :=
      sum_congr rfl fun j hj => by simp [ψ,ne_of_mem_of_not_mem hj hi]
    rw [he,show ψ i = f by simp [ψ],add_comm] at hh
    exact le_sub_iff_add_le.mpr hh

theorem trans_extent (X : Op V) : extent Xᵀ = extent X := by
  apply le_antisymm (minimal (Lieb.transpose (costed X)))
  have h := Lieb.transpose (costed Xᵀ)
  rw [transpose_transpose] at h
  exact minimal h

variable {L : Levels A}

theorem Fast.bare_sum (h : Fast L o p Y a) :
    ∑ i, extent (bracket p Y (leg o i)) ≤ a := by
  apply extent_sum
  intro φ hf
  exact (le_abs_self _).trans ((h.bare zero_le_one hf).trans_eq (mul_one _))

theorem Fast.raised_sum (h : Fast L o p Yᵀ a) (hp : |p| = 1) :
    ∑ i, extent (bracket p Y (leg o i)ᵀ) ≤ a := by
  have he : p*p=1 := by rw [← sq,← sq_abs,hp,one_pow]
  refine le_trans (sum_le_sum fun i _ => ?_) h.bare_sum
  rw [← trans_extent]
  have hh (X : Op V) : (bracket p Y Xᵀ)ᵀ = (-p) • bracket p Yᵀ X := by
    rw [bracket,bracket,transpose_sub,transpose_mul,transpose_smul,transpose_mul,transpose_transpose,
      neg_smul,smul_sub,smul_smul,he,one_smul]
    abel
  rw [hh]
  exact minimal (((costed _).scale (-p)).mono (by rw [abs_neg,hp,one_mul]))

theorem Fast.smooth_sum (h : Fast L o p Y a) (r : ℝ) :
    ∑ i, extent (bracket p Y (blur L r (leg o i))) ≤ Lieb.cost * a := by
  apply extent_sum
  intro φ hf
  exact (le_abs_self _).trans ((h.smooth zero_le_one hf r).trans_eq (by rw [mul_one]))

theorem Fast.second_sum (h : Fast L o p Y a) (T : ℝ) :
    ∑ i, extent (bracket p Y (second L T (leg o i))) ≤ toll T * (Lieb.cost * a) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.smooth_sum (2048/T)) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he (X : Op V) : bracket p Y (toll T • X) = toll T • bracket p Y X := by
    rw [bracket,bracket,mul_smul_comm,smul_mul_assoc,smul_comm p,smul_sub]
  rw [second,he]
  exact minimal (((costed _).scale (toll T)).mono (by rw [abs_of_pos (show 0 < toll T from Real.exp_pos _)]))

end Surge

end Kondo
