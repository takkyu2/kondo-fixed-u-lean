module

public import Kondo.GoldenResolvent

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Golden

open Info

variable {I : Type} [Fintype I] [DecidableEq I]
  {U R : Matrix I I ℝ} {p q c P Q : I → ℝ} {t : ℝ}
  {V : Type} [Fintype V] {A B : Op V} {T : ℝ}

theorem logs (hu : U * Uᵀ = 1) (hr : R * Rᵀ = 1)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (hc : ∀ x, 0 < c x) :
    let w := fun i j => p i * ((Uᵀ * R) i j)^2
    let a := fun x => gram U p x x
    let b := fun x => gram R q x x
    (∑ x, (a x * Real.log (c x) - (a x*c x-b x)/c x)) +
      (∑ i, ∑ j, w i j * (Real.log (p i) - Real.log (q j))) ≥ 0 := by
  intro w a b
  let f := fun s => (∑ x, debit (a x) (b x) (c x) s) -
    ∑ i, ∑ j, w i j * Real.log (line (p i) (q j) s)
  let g := fun s => (∑ x, rate (a x) (b x) (c x) s) -
    ∑ i, ∑ j, w i j * slope (p i) (q j) s
  have hd (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g s) s :=
    (HasDerivAt.fun_sum (u := univ) (fun x _ => deriv (a x) (b x) (hc x) hs)).sub
      (HasDerivAt.fun_sum (u := univ) fun i _ =>
        HasDerivAt.fun_sum (u := univ) fun j _ => line_deriv (hp i) (hq j) hs (w i j))
  have hm : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
    intro s hs
    have hs' := interior_subset hs
    rw [interior_Icc] at hs
    apply nonneg_of_mul_nonneg_right _ hs.1
    simp only [g,mul_sub,Finset.mul_sum,rate_eq _ _ (hc _) hs',
      slope_eq (hp _) (hq _) hs',sum_sub_distrib,w,a,b,total hr]
    have hx := bound hu hr hp hq (fun x => probe (c x) s) hs'
    rw [sum_sub_distrib] at hx
    linarith only [hx]
  have hh := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [f,debit,line,zero_mul,add_zero,one_mul,add_sub_cancel,Real.log_one,mul_zero,
    zero_div,sum_const_zero,sub_zero,← mul_div_assoc,mul_one] at hh
  simp only [mul_sub,sum_sub_distrib] at hh ⊢
  linarith only [hh]

end Golden

end Kondo
