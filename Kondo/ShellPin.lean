module

public import Kondo.ShellMoment

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {A B : Matrix (I × V) (I × V) ℝ} {a b : ℝ}

def TimePin (A : Matrix (I × V) (I × V) ℝ) (a : ℝ) :=
  ∀ x y, (∑ j, |A x (j,y)|) ≤ a ∧ (∑ j, |A (j,y) x|) ≤ a

section
omit [Fintype V] [DecidableEq V] [DecidableEq I]

theorem TimePin.mono (h : TimePin A a) (hl : a ≤ b) : TimePin A b :=
  fun i j => ⟨(h i j).1.trans hl,(h i j).2.trans hl⟩

theorem TimePin.sym (h : TimePin A a) : TimePin Aᵀ a :=
  fun i j => ⟨(h i j).2,(h i j).1⟩

theorem TimePin.sub (h : TimePin A a) (k : TimePin B b) : TimePin (A-B) (a+b) := by
  intro x y
  constructor
  · simp only [Matrix.sub_apply]
    exact (sum_le_sum (fun j _ => abs_sub _ _)).trans
      ((sum_add_distrib).trans_le (add_le_add (h x y).1 (k x y).1))
  simp only [Matrix.sub_apply]
  exact (sum_le_sum (fun j _ => abs_sub _ _)).trans
    ((sum_add_distrib).trans_le (add_le_add (h x y).2 (k x y).2))

theorem TimePin.shift (h : TimePin A a) (k : TimePin B b) {d : ℝ} (hd : 0 ≤ d) :
    TimePin (A+d • B) (a+d*b) := by
  intro x y
  have he (i j : I × V) : |(A+d • B) i j| ≤ |A i j|+d*|B i j| := by
    rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg hd])
  constructor
  · refine (sum_le_sum (fun j _ => he x (j,y))).trans ?_
    rw [sum_add_distrib,← Finset.mul_sum]
    exact add_le_add (h x y).1 (mul_le_mul_of_nonneg_left (k x y).1 hd)
  refine (sum_le_sum (fun j _ => he (j,y) x)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (h x y).2 (mul_le_mul_of_nonneg_left (k x y).2 hd)

end

theorem TimePin.left (h : TimePin A a) (ha : 0 ≤ a) (k : schur B ≤ 1)
    (x : I × V) (y : V) : (∑ j, |(B*A) x (j,y)|) ≤ a := by
  simp only [Matrix.mul_apply]
  refine (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ _)).trans ?_
  simp only [abs_mul]
  rw [sum_comm]
  refine le_trans ?_ (show (∑ z, |B x z|)*a ≤ a from mul_le_of_le_one_left ha
    ((schur_row _ _).trans k))
  rw [Finset.sum_mul]
  exact sum_le_sum fun z _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h z y).1 (abs_nonneg _)

theorem TimePin.pass (h : TimePin A a) (ha : 0 ≤ a) (k : schur B ≤ 1)
    (he : A*B = B*A) : TimePin (B*A) a := by
  intro x y
  refine ⟨h.left ha k x y,?_⟩
  have hh := h.sym.left ha (show schur Bᵀ ≤ 1 by rwa [schur_sym]) x y
  rw [← transpose_mul,he] at hh
  exact hh

end Mesh

end Kondo
