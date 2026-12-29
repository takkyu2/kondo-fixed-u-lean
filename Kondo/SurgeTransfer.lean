module

public import Kondo.LiebTwice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

variable (L : Levels A)

theorem transfer_re (t p : ℝ) (X Y : Op V) :
    bracket p Y (waveRe L t X) = waveRe L t (bracket p (waveRe L t Y) X) +
      waveIm L t (bracket p (waveIm L t Y) X) := by
  have hl : waveRe L t (waveRe L t Y * X) + waveIm L t (waveIm L t Y * X) =
      Y * waveRe L t X := by
    rw [re_mul,im_mul,Lieb.commute L t t]
    conv_rhs => rw [← recover L t Y,Matrix.add_mul]
    abel
  have hr : waveRe L t (X * waveRe L t Y) + waveIm L t (X * waveIm L t Y) =
      waveRe L t X * Y := by
    rw [re_mul,im_mul,Lieb.commute L t t]
    conv_rhs => rw [← recover L t Y,Matrix.mul_add]
    abel
  rw [bracket,bracket,bracket,map_sub,map_sub,map_smul,map_smul,sub_add_sub_comm,
    ← smul_add,hl,hr]

theorem transfer_im (t p : ℝ) (X Y : Op V) :
    bracket p Y (waveIm L t X) = waveIm L t (bracket p (waveRe L t Y) X) -
      waveRe L t (bracket p (waveIm L t Y) X) := by
  have hl : waveIm L t (waveRe L t Y * X) - waveRe L t (waveIm L t Y * X) =
      Y * waveIm L t X := by
    rw [im_mul,re_mul,Lieb.commute L t t]
    conv_rhs => rw [← recover L t Y,Matrix.add_mul]
    abel
  have hr : waveIm L t (X * waveRe L t Y) - waveRe L t (X * waveIm L t Y) =
      waveIm L t X * Y := by
    rw [im_mul,re_mul,Lieb.commute L t t]
    conv_rhs => rw [← recover L t Y,Matrix.mul_add]
    abel
  rw [bracket,bracket,bracket,map_sub,map_sub,map_smul,map_smul,sub_sub_sub_comm,
    ← smul_sub,hl,hr]

open MeasureTheory

theorem many (F : Family V) (X : V × Bool → Op V) (r : ℝ) (hq : 0 ≤ q)
    (h : ∀ t, |∑ i, F i (Lieb.wave L r t (X i))| ≤ growth 64 |t| * q) :
    |∑ i, F i (blur L r (X i))| ≤ Lieb.cost*q := by
  have hh (i : V × Bool) := convolution L (F i) (X i) r
  apply weight_bound hq h
  · simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => (hh i).1
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (hh i).1)]
  exact sum_congr rfl fun i _ => (hh i).2

theorem pass {φ : Probe V} (hf : Test φ q) {F : Op V →ₗ[ℝ] Op V}
    (hF : ∀ {X a}, Cap X a → Cap (F X) (2*a)) : Test (φ.comp F) (2*q) := by
  intro Y b hy
  exact (hf (hF hy)).trans_eq (by ring)

end Surge

end Kondo
