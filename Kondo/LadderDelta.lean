module

public import Kondo.LadderPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M D : Type} {d : I → I → ℝ} {f g : I → ℝ} {w v : List M → ℝ}
  {a b c h p q r s t u : ℝ} {m : List M} {i j : I}
  {C U : I → I → ℝ} {V P Q : I → Poly I M} {dt : ℝ}
  {A B H : Matrix I I ℝ} {W Z R : I → Wire I M}
variable {ψ : M → M → ℝ} {l : ℝ}

theorem ChargeMap.product (h : ChargeMap ψ) (hq : 0 < q) (hl : 0 < l) (m n : List M) :
    priceAt ψ q l (n++m) ≤ priceAt ψ q l m * priceAt ψ q l n +
      ticket (q*l) m / l * (ticket (q*l) n * acrossCost ψ m n) := by
  have hu : 1+collision ψ (n++m)/l ≤
      (1+collision ψ m/l)*(1+collision ψ n/l) + acrossCost ψ m n/l := by
    have hp := div_le_div_of_nonneg_right (h.join m n) hl.le
    rw [add_div,add_div] at hp
    linarith only [hp,mul_nonneg (div_nonneg (h.pos m) hl.le) (div_nonneg (h.pos n) hl.le)]
  have ht := mul_le_mul_of_nonneg_left hu (show 0 ≤ ticket (q*l) (n++m) by
    unfold ticket;positivity)
  refine ht.trans_eq ?_
  simp only [ticket,priceAt,List.length_append,pow_add]
  ring

theorem attenuate {k n : ℕ} (hr : 0 < r) (hu : 2*r ≤ 1) (hk : k ≤ n) (hk' : 1 ≤ k) :
    (n:ℝ)*r^n ≤ k*r^k := by
  induction n, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    rw [Nat.cast_succ,pow_succ,mul_comm (r^n),← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hi : (1:ℝ) ≤ n := by exact_mod_cast hk'.trans hn
    linarith only [mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ n+1 by positivity),hi]

theorem discount (hq : 0 < q) (hl : 0 < l) (hs : 2*l ≤ s) (m : List M) :
    ticket (q*l) m * m.length ≤ (l/s)*ticket (q*s) m := by
  have hs' : 0 < s := by linarith
  have hr : 2*(l/s) ≤ 1 := by rw [← mul_div_assoc,div_le_one hs']; exact hs
  rw [ticket,ticket,show q*l = (l/s)*(q*s) by field_simp,mul_pow,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  by_cases hm : m = []
  · simp [hm]
    positivity
  simpa [mul_comm] using attenuate (div_pos hl hs') hr
    (List.length_pos_of_ne_nil hm) (by decide)

end Reduction

end Kondo
