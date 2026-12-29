module

public import Kondo.SurgeRows
public import Kondo.PinchCold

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

variable {m : ℕ}

theorem moment_nn [dv : DecidableEq V] (hw : State ω) (f : V → ℝ) :
    0 ≤ ω (M f*M f) := by
  have hd := Subsingleton.elim dv (fun i j : V => Classical.propDecidable (i=j))
  subst dv
  simpa only [M_trans] using hw.2.2 (M f)

theorem spin_pair (hg : 0 ≤ g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    (f : Cube m → ℝ) :
    let v := fun c => bulk m g u T c (M f*M f)
    v false ≤ factor u T * v true ∧ v true ≤ factor u T * (v false + ∑ i, f i^2) := by
  intro v
  obtain ⟨_,h1,h2⟩ := majorant hu ht
  have hn (c : Bool) : 0 ≤ v c := by
    have hw : State (bulk m g u T c) := Measurement.active hg hu.le ht c m
    exact moment_nn hw f
  refine ⟨(Pinch.comparison m hg hu hc ht f).trans (mul_le_mul_of_nonneg_right h1 (hn true)),?_⟩
  have hp := scale_positive hu ht
  have hq : 0 ≤ ∑ i, f i^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hh : v true ≤ scale u T * (3*v false + 2*∑ i, f i^2) := cubic m hg hu hc ht f
  refine hh.trans ?_
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc (scale u T) 2]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [h2,hp]) (hn false))
    (mul_le_mul_of_nonneg_right (by linarith only [h2,hp]) hq)

theorem magnetic (hg : 0 ≤ g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    (m : ℕ) (c d : Bool) :
    bulk m g u T c (M cubeColor*M cubeColor) ≤
      factor u T * bulk m g u T d (M cubeColor*M cubeColor) := by
  by_cases he : c = d
  · subst d
    exact le_mul_of_one_le_left (le_trans (by positivity) (mass_floor hg hu.le ht c m))
      (majorant hu ht).1
  cases c <;> cases d
  · contradiction
  · exact (spin_pair hg hu hc ht cubeColor).1
  · have hh := cubic m hg hu hc ht cubeColor
    simp only [sq (cubeColor _),(cube_bip m).1,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
    have hm := mass_floor hg hu.le ht false m
    have hn := le_trans (by positivity) hm
    refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (majorant hu ht).2.2 hn))
    rw [show (11:ℝ)*scale u T = scale u T * 11 by ring,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (scale_positive hu ht).le
    unfold bulk at hm ⊢
    linarith only [hm]
  contradiction

theorem rows (hg : 0 ≤ g) (hu : 0 < u) (hc : 3*g/4+u/2 ≤ 1) (ht : 0 < T)
    (c d : Bool) (j : Cube m) :
    row g u T c j ≤ factor u T * row g u T d j := by
  have h := magnetic hg hu hc ht m c d
  rw [row_mass hg hu.le ht c j,row_mass hg hu.le ht d j,
    mul_left_comm (factor u T)] at h
  exact le_of_mul_le_mul_left h (Cubic.volume m)

end Surge

end Kondo
