module

public import Kondo.LiebRotate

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

theorem Ripple.half (h : Ripple o p ((2:ℝ) • X) (d+d)) : Ripple o p X d := by
  intro φ q hq hf
  have hh := h φ q hq hf
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  linarith

variable (L : Levels (H o J g u))

theorem repeat_bound (h : Grid o J g u) (hx : Local o p X) (t s : ℝ) :
    let d := growth 32 |s| * Real.exp (1024* |t|)
    Both L t p (waveRe L s X) o d ∧ Both L t p (waveIm L s X) o d := by
  intro d
  have e (r : ℝ) (hr : |r| ≤ |s| + |t|) : Both L r p X o d := by
    have hg : growth 32 |r| ≤ d := by
      unfold d growth
      rw [mul_assoc,← Real.exp_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hr (by norm_num))) (by norm_num)
    have hh := propagate L h r hx
    exact ⟨hh.1.mono hg,hh.2.mono hg⟩
  have e1 := e (t+s) (by rw [add_comm t]; exact abs_add_le _ _)
  have e2 := e (t-s) (by rw [abs_sub_comm]; exact abs_sub _ _)
  have e3 := e (s+t) (abs_add_le _ _)
  have e4 := e (s-t) (abs_sub _ _)
  refine ⟨⟨Ripple.half ?_,Ripple.half ?_⟩,⟨Ripple.half ?_,Ripple.half ?_⟩⟩
  · rw [double_re]
    exact e1.1.add e2.1
  · rw [double_mix]
    exact e1.2.add e2.2
  · rw [commute,double_mix]
    exact e3.2.add e4.2
  rw [double_im]
  exact e2.1.sub e1.1

theorem smoothed_pair (h : Grid o J g u) (hx : Local o p X) (t r : ℝ) :
    Both L t p (blur L r X) o (cost * Real.exp (1024* |t|)) := by
  have hh (F : Op V →ₗ[ℝ] Op V)
      (hF : ∀ s, Ripple o p (F (waveRe L s X)) (growth 32 |s| * Real.exp (1024* |t|)) ∧
        Ripple o p (F (waveIm L s X)) (growth 32 |s| * Real.exp (1024* |t|))) :
      Ripple o p (F (blur L r X)) (cost * Real.exp (1024* |t|)) := by
    intro φ q hq hf
    rw [mul_assoc]
    refine filter_bound L ((detect o p φ).comp F) X r (by positivity) (fun s => ?_)
    apply wave_cost
    · rw [← mul_assoc]
      exact (hF s).1 φ q hq hf
    rw [← mul_assoc]
    exact (hF s).2 φ q hq hf
  exact ⟨hh (waveRe L t) (fun s => ⟨(repeat_bound L h hx t s).1.1,
    (repeat_bound L h hx t s).2.1⟩),
    hh (waveIm L t) (fun s => ⟨(repeat_bound L h hx t s).1.2,(repeat_bound L h hx t s).2.2⟩)⟩

end Lieb

end Kondo
