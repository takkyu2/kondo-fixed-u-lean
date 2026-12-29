module

public import Kondo.PinchDominance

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

theorem fast_leg (h : Grid o J g u) (i : V × Bool) :
    Cap (comm (H o J g u) (leg o i)) 8 := by
  have hv := (LocalCost.site h.inj h.pos h.rep).mono h.cost
  have hv' := hv.2 {i.1} _ _ (Confined.field o i.1 i.2) (unit_leg h.inj i)
    LinearMap.id 1 zero_le_one (fun _ _ _ _ _ hf => by simpa only [LinearMap.id_apply,one_mul] using hf)
  have hk : Cap (comm (kinetic o J) (leg o i)) 6 := by
    rw [leg,comm_swap,comm_free h.inj,neg_neg]
    refine (Cap.sum univ fun k _ => (unit_leg h.inj (k,i.2)).scale (J i.1 k)).mono ?_
    simpa only [mul_one] using h.row i.1
  have he (A B : Op V) : comm (A+B) (leg o i) = comm A (leg o i) + comm B (leg o i) := by
    simp only [comm,Matrix.add_mul,Matrix.mul_add]
    abel
  change Cap (comm (kinetic o J + total V (vertex g u)) (leg o i)) 8
  rw [he]
  exact (hk.add hv').mono (by norm_num)

theorem wave_diff (L : Levels A) (hx : Cap (comm A X) 8)
    {φ : Probe V} (hf : Test φ q) (t : ℝ) :
    |φ (waveRe L t X) - φ X| ≤ q * 16 * |t| := by
  have hb (s : ℝ) : ‖-φ (waveIm L s (comm A X))‖ ≤ q*16 := by
    rw [Real.norm_eq_abs,abs_neg,show (16:ℝ) = 2*8 by norm_num]
    exact hf (wave_cap L s hx).2
  have he := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (re_rate L φ X s).hasDerivWithinAt) (fun s _ => hb s)
    (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [(start L X).1,sub_zero,Real.norm_eq_abs] using he

theorem polynomial (x : ℝ) : 3*x ≤ Real.exp (2*x^2) := by
  rw [two_mul,Real.exp_add]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ x^2 + 1) (Real.add_one_le_exp (x^2)) 2
  rw [← sq]
  exact le_trans (b := (x^2+1)^2) (by
    nlinarith [sq_nonneg (x^2-1/4),sq_nonneg (x-3/5)]) he

theorem attenuate (t : ℝ) :
    Lieb.weight t * (16 * |t|) ≤ Real.exp (-512*t^2) * (1/3) := by
  have hh := polynomial (16 * |t|)
  rw [mul_pow,sq_abs,show (2:ℝ)*(16^2*t^2) = 512*t^2 by ring] at hh
  have he : 16 * |t| ≤ Real.exp (512*t^2)*(1/3) := by linarith
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos (-1024*t^2)).le).trans_eq ?_
  rw [← mul_assoc,← Real.exp_add]
  congr 2
  ring

end Surge

end Kondo
