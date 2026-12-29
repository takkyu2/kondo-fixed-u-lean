module

public import Kondo.InfoOne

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

def probe (b t : ℝ) := 1/line 1 b t

def debit (p q b t : ℝ) :=
  p * Real.log (line 1 b t) - (p*b-q) * (t/line 1 b t)

def rate (p q b t : ℝ) :=
  p * slope 1 b t - (p*b-q) * (probe b t)^2

theorem deriv (p q : ℝ) {b : ℝ} (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (debit p q b) (rate p q b t) t := by
  have h0 := line_pos zero_lt_one hb ht
  have hl : HasDerivAt (line 1 b) (b-1) t := by
    have hx := ((hasDerivAt_id' t).mul_const (b-1)).const_add 1
    rw [one_mul] at hx
    exact hx
  have he : HasDerivAt (fun x => x/line 1 b x) (probe b t ^ 2) t := by
    have hx := (hasDerivAt_id' t).div hl h0.ne'
    rw [show (1*line 1 b t - t*(b-1))/(line 1 b t)^2 = (probe b t)^2 by
      rw [one_mul,show line 1 b t - t*(b-1) = 1 by unfold line;ring,probe,div_pow,one_pow]] at hx
    exact hx
  exact (line_deriv zero_lt_one hb ht p).sub (he.const_mul _)

theorem rate_eq (p q : ℝ) {b : ℝ} (hb : 0 < b) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t * rate p q b t = p -
      (2*p*probe b t - line p q t*(probe b t)^2) := by
  have h0 := (line_pos zero_lt_one hb ht).ne'
  rw [rate,mul_sub,slope_eq zero_lt_one hb ht]
  unfold probe
  field_simp
  unfold line
  ring

end Golden

end Kondo
