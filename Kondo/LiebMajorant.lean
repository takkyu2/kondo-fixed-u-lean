module

public import Kondo.LiebCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Lieb

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y : Op V} {g u T a b t p q d : ℝ}

def growth (C t : ℝ) := C * Real.exp (1024*t)

theorem growth_pos (h : 0 ≤ a) (t : ℝ) : 0 ≤ growth a t :=
  mul_nonneg h (Real.exp_pos _).le

theorem majorize {f f' : ℝ → ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 ≤ 16*q)
    (hb : ∀ t, 0 ≤ t → f' t ≤ 512 * growth d t * q) (ht : 0 ≤ t) :
    f t ≤ growth (16+d/2) t * q := by
  let z (x : ℝ) := f x - growth (d/2) x * q
  have hz (x : ℝ) : HasDerivAt z (f' x - 512 * growth d x * q) x := by
    have hr := ((((hasDerivAt_id' x).const_mul (1024:ℝ)).exp).const_mul (d/2)).mul_const q
    convert (hf x).sub hr using 1 <;> first | rfl | (unfold growth; ring)
  have hm : AntitoneOn z (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x _ => (hz x).continuousAt.continuousWithinAt)
      (fun x _ => (hz x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hz x).deriv]
    exact sub_nonpos.mpr (hb x (interior_subset hx))
  have hk := hm (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show t ∈ Set.Ici 0 from ht) ht
  simp only [z,growth,mul_zero,Real.exp_zero,mul_one] at hk
  unfold growth
  have hi : 1 ≤ Real.exp (1024*t) := Real.one_le_exp (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hi hq, mul_nonneg
    hd hq]

theorem growth_bound {f f' : ℝ → ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : |f 0| ≤ 16*q)
    (hb : ∀ t, 0 ≤ t → |f' t| ≤ 512 * growth d t * q) (ht : 0 ≤ t) :
    |f t| ≤ growth (16+d/2) t * q := by
  apply abs_le'.mpr
  exact ⟨majorize hq hd hf (le_trans (le_abs_self _) h0)
    (fun t h => le_trans (le_abs_self _) (hb t h)) ht,
    majorize hq hd (f := fun x => -f x) (f' := fun x => -f' x) (fun x => (hf x).neg)
      (le_trans (neg_le_abs _) h0) (fun t h => le_trans (neg_le_abs _) (hb t h)) ht⟩

end Lieb

end Kondo
