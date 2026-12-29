module

public import Kondo.LiebWave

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

variable (L : Levels A)

theorem re_rate (φ : Probe V) (X : Op V) (t : ℝ) :
    HasDerivAt (fun r => φ (waveRe L r X)) (-(φ (waveIm L t (comm A X)))) t := by
  simp only [waveRe,waveIm,expand,energy,← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  convert (((((hasDerivAt_id' t).mul_const (L.e i-L.e j)).cos).mul_const
    (L.rep X i j)).mul_const (φ (back L (Matrix.single i j 1)))) using 1
  ring

theorem im_rate (φ : Probe V) (X : Op V) (t : ℝ) :
    HasDerivAt (fun r => φ (waveIm L r X)) (φ (waveRe L t (comm A X))) t := by
  simp only [waveRe,waveIm,expand,energy]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  convert (((((hasDerivAt_id' t).mul_const (L.e i-L.e j)).sin).mul_const
    (L.rep X i j)).mul_const (φ (back L (Matrix.single i j 1)))) using 1
  ring

def Both (t p : ℝ) (X : Op V) (o : V → ℕ) (d : ℝ) :=
  Ripple o p (waveRe L t X) d ∧ Ripple o p (waveIm L t X) d

theorem Both.product {L : Levels A} (hx : Both L t p X o d) (hy : Both L t q Y o d)
    (hq : |q| = 1) (hc : Cap X 2) (hk : Cap Y 2) : Both L t (p*q) (X*Y) o (16*d) := by
  obtain ⟨hr,hi⟩ := wave_cap L t hc
  obtain ⟨hs,hj⟩ := wave_cap L t hk
  unfold Both
  rw [re_mul,im_mul]
  exact ⟨((hx.1.product hy.1 hq hr hs).sub (hx.2.product hy.2 hq hi hj)).mono (by linarith),
    ((hx.2.product hy.1 hq hi hs).add (hx.1.product hy.2 hq hr hj)).mono (by linarith)⟩

theorem Both.comm {L : Levels A} (hx : Both L t 1 X o d) (hy : Both L t p Y o d)
    (hp : |p| = 1) (hc : Cap X 2) (hk : Cap Y 2) :
    Both L t p (Kondo.comm X Y) o (32*d) := by
  have h := hx.product hy hp hc hk
  have k := hy.product hx (by simp) hk hc
  rw [one_mul] at h
  rw [mul_one] at k
  unfold Both
  rw [Kondo.comm,map_sub,map_sub]
  exact ⟨(h.1.sub k.1).mono (by linarith),(h.2.sub k.2).mono (by linarith)⟩

end Lieb

end Kondo
