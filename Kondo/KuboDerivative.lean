module

public import Kondo.KuboCost
public import Kondo.Boltz

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Kubo

variable {V : Type} [Fintype V] {A X : Op V} {T g u h : ℝ} {c : Bool}

/-- The normalized Duhamel correlation with the exact same particle
selection as the Gibbs trace. -/
def dynamical (A X : Op V) (T : ℝ) (c : Bool) :=
  integral ((-1/T) • A) X (selectQ V c*X*selectQ V c) / partitionQ A T c

def field (A X : Op V) (T : ℝ) (c : Bool) (h : ℝ) :=
  gibbs (A-h • X) T c X

theorem derivative (ht : 0 < T) (hp : totalQ V*A = A*totalQ V)
    (hx : totalQ V*X = X*totalQ V) (hz : 0 < partitionQ (A-h • X) T c) :
    HasDerivAt (field A X T c)
      ((dynamical (A-h • X) X T c - (field A X T c h)^2)/T) h := by
  have hc := select_comm hp c
  have he := select_comm hx c
  let P := selectQ V c
  have hh : P*((-1/T) • (A-h • X)) = ((-1/T) • (A-h • X))*P := by
    unfold P
    rw [mul_smul_comm,smul_mul_assoc,Matrix.mul_sub,Matrix.sub_mul,
      mul_smul_comm,smul_mul_assoc,hc,he]
  have hd := tilted A X P T h
  rw [once hh (select_sq c) he] at hd
  have hn := tilted A X (P*X*P) T h
  have ht' := hn.div hd hz.ne'
  convert! ht' using 1
  let z := partitionQ (A-h • X) T c
  let x := trace (exp ((-1/T) • (A-h • X)) * (P*X*P))
  let i := integral ((-1/T) • (A-h • X)) X (P*X*P)
  change (i/z - (x/z)^2)/T = (i/T*z - x*(x/T))/z^2
  change 0 < z at hz
  field_simp

end Kubo

end Kondo
