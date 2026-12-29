module

public import Kondo.BellRow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bell

open Choi Fold Sectors SpinSign

variable {V S : Type} [Fintype V] [Fintype S] [DecidableEq S]
  {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u T x a d : ℝ}

def weight (a : ℝ) (p q : Count V) : ℝ := Real.exp (-(a*((p.val:ℝ)-q.val)^2))

theorem mirror (p q : Count V) : weight a p q = weight a q p := by
  rw [weight,weight,sub_sq_comm]

theorem quadratic (hd : 1 ≤ d) (ha : 1 ≤ a*d^2) (v : Count V → ℝ) :
    ∑ p, ∑ q, weight a p q * (v p * v q) ≤ 8*d*∑ p, v p * v p := by
  let f (p q : Count V) := weight a p q * (v q * v q)
  have h1 : ∑ q, ∑ p, f p q ≤ 8*d*∑ q, v q * v q := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun q _ => ?_
    unfold f
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row hd ha _ q.val) (mul_self_nonneg _)
  have h2 : ∑ p, ∑ q, weight a p q * (v p * v q) ≤
      ∑ p, ∑ q, (f p q + f q p) / 2 := by
    refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
    unfold f
    rw [mirror (a := a) q p,← mul_add,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (v p-v q)]) (Real.exp_pos _).le
  simp only [← Finset.sum_div,Finset.sum_add_distrib] at h2
  rw [Finset.sum_comm (f := f)] at h2
  linarith

def cutoff (V : Type) [Fintype V] (a : ℝ) : Duo (Bits V) :=
  ∑ p : Count V, ∑ q : Count V, weight a p q • (sector p ⊗ₖ sector q)

theorem cutoff_entry (V : Type) [Fintype V] :
    cutoff V a = diagonal (fun z : Electron V => weight a (index z.1) (index z.2)) := by
  ext ⟨x,y⟩ ⟨z,t⟩
  by_cases hx : x = z <;> by_cases hy : y = t <;>
    simp [cutoff,Matrix.sum_apply,kroneckerMap_apply,sector,hx,hy,eq_comm]

theorem single (hd : 1 ≤ d) (ha : 1 ≤ a*d^2) (B : Mat V) :
    trace ((B ⊗ₖ B)*cutoff V a) ≤ 8*d*trace ((B ⊗ₖ B)*mask V) := by
  simp only [cutoff,mask,Finset.mul_sum,mul_smul_comm,← mul_kronecker_mul,trace_sum,
    trace_smul,smul_eq_mul,trace_kronecker]
  simpa only [Finset.mul_sum] using quadratic hd ha (fun p => trace (B*sector p))

theorem block (hd : 1 ≤ d) (ha : 1 ≤ a*d^2) {B : Duo (Bits V)}
    (h : Choi.Good (fun _ _ : Unit => B)) :
    trace (B*cutoff V a) ≤ 8*d*trace (B*mask V) := by
  obtain ⟨D,_,A,hA⟩ := h
  dsimp only at hA
  rw [hA () (),Finset.sum_mul,Finset.sum_mul,trace_sum,trace_sum,Finset.mul_sum]
  exact sum_le_sum fun _ _ => single hd ha _

theorem ratio (hd : 1 ≤ d) (ha : 1 ≤ a*d^2) {P : Whole S (Bits V)} (h : Preserves P) :
    trace (P * onDiag (fun _ => cutoff V a)) ≤ 8*d*trace (P*onDiag (fun _ => mask V)) := by
  have he (D : Duo (Bits V)) :
      trace (P * onDiag (fun _ => D)) = ∑ s, trace (blockAt P s s * D) := by
    have he' (Q : Whole S (Bits V)) : trace Q = ∑ s, trace (blockAt Q s s) := by
      rw [Matrix.trace,Fintype.sum_prod_type]
      rfl
    rw [he']
    simp [block_mul,block_diag]
  rw [he,he,Finset.mul_sum]
  exact sum_le_sum fun s _ => block hd ha (h s s)

end Bell

end Kondo
