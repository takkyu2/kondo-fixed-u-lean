module

public import Kondo.LiebGaussian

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

open MeasureTheory

variable (L : Levels A)

def blur (r : ℝ) := paint L fun z => smooth (z-r)
def wave (r t : ℝ) := paint L fun z => Real.cos (t*(z-r))

theorem wave_eq (r t : ℝ) (X : Op V) :
    wave L r t X = Real.cos (t*r) • waveRe L t X + Real.sin (t*r) • waveIm L t X := by
  apply Slab.rep_inj L
  ext i j
  simp only [wave,waveRe,waveIm,map_add,map_smul,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,paint_entry,mul_sub t _ r,Real.cos_sub]
  ring

theorem convolution (φ : Probe V) (X : Op V) (r : ℝ) :
    Integrable (fun t => weight t * φ (wave L r t X)) ∧
    ∫ t, weight t * φ (wave L r t X) = area * φ (blur L r X) := by
  let f (i j : Config V) (t : ℝ) := weight t * Real.cos (t*(L.e i-L.e j-r)) *
    L.rep X i j * φ (back L (Matrix.single i j 1))
  have hi (i j) : Integrable (f i j) :=
    ((absolute _).mul_const _).mul_const _
  have he (t : ℝ) : weight t * φ (wave L r t X) = ∑ i, ∑ j, f i j t := by
    simp only [wave,expand,Finset.mul_sum,f,mul_assoc]
  simp only [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j,?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp only [blur,expand,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_mul_const,integral_mul_const,gauss]
  ring

end Lieb

end Kondo
