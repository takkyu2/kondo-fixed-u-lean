module

public import Kondo.SurgeFloor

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

theorem simplify {b c d n p z : ℝ} (hc : 0 < c) (hd : 0 < d) (hn : 0 < n)
    (hz : 0 ≤ z) (h0 : 1 ≤ d * (p * Real.sqrt n))
    (h : p*(n/25*z) ≤ c*(Real.sqrt n*b^2+4*b)) :
    z ≤ 25*d*c * (3*b^2+2/n) := by
  let r := Real.sqrt n
  have hr : 0 < r := Real.sqrt_pos.mpr hn
  have he : r^2 = n := Real.sq_sqrt hn.le
  have hv : r*z ≤ 25*d*c*(r*b^2+4*b) := by
    calc
      _ ≤ d*(p*r)*(r*z) := le_mul_of_one_le_left (by positivity) h0
      _ = 25*d*(p*(n/25*z)) := by rw [← he]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 25*d)).trans_eq (by
        change 25*d*(c*(r*b^2+4*b)) = _
        ring)
  have hw : r*b^2+4*b ≤ r*(3*b^2+2/n) := by
    rw [← he]
    field_simp
    nlinarith [sq_nonneg (r*b-1)]
  apply le_of_mul_le_mul_left _ hr
  exact hv.trans ((mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 25*d*c)).trans_eq
    (by ring))

def scale (u T : ℝ) := 25 * Bell.scale u T * price T

theorem scale_positive (hu : 0 < u) (ht : 0 < T) : 0 < scale u T :=
  mul_pos (mul_pos (by norm_num) (Pinch.scale_pos hu ht)) (price_pos T)

theorem continuity (hu : 0 < u) (ht : 0 < T) : ContinuousAt (scale u) T := by
  unfold scale Bell.scale price margin toll
  fun_prop (disch := positivity)

theorem compare [Nonempty V] {L : Levels (H o J g u)} {η : V → ℝ}
    (h : Grid o J g u) (hj : bipartite J η) (hd : Profile L o D)
    (hu : 0 < u) (ht : 0 < T)
    (hp : 0 < partitionQ (H o J g u) T true) (hq : 0 < partitionQ (H o J g u) T false) :
    let A := H o J g u
    gibbs A T true (D*D) ≤ scale u T * (3*gibbs A T false (D*D)+2/Fintype.card V) := by
  intro A
  have hz : 0 ≤ gibbs A T true (D*D) := by
    simpa only [hd.symm] using (Fluct.active (H_trans _ _ _ _ h.symm) hp).2.2 D
  have hw := Fluct.active (H_trans _ _ _ _ h.symm) hq
  have hh := (floor h hd hp hq).trans (cap_main h hd hw)
  have he := simplify (price_pos T) (Pinch.scale_pos hu ht) (by positivity : 0 < (Fintype.card V:ℝ))
    hz (Pinch.lower h hj hu ht hq) hh
  rw [rms_sq hw,hd.symm] at he
  exact he

end Surge

end Kondo
